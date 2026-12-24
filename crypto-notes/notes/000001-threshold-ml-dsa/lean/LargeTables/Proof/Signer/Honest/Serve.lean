import LargeTables.Proof.Signer.Honest.Guided

/-! # One list: List and Number -/
noncomputable section
namespace LargeTables.Signer.Honest
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} (H : Bytes → Out) (key : Key) (G : Guide p) (V : Vault p) (l : Listing p)

/-- The shift, the pick, the challenge and the true number of a position, and its verdict. -/
def plusAt (i : ℕ) : Plus := G (V.coins l.coin, l, i)
def pickAt (i : ℕ) : Option Chal := l.positions[i]?.bind fun x => firstAdmitted (chalAt H key l x (plusAt G V l i))
def cAt (i : ℕ) : Chal := (pickAt H key G V l i).getD 0
def dAt (i : ℕ) : Long := l.positions[i]?.elim 0 fun x => statistic key.2 (V.nonces x.attempt) (cAt H key G V l i) + (V.kits x.kit).mask
def PassAt (i : ℕ) : Prop := ∃ x ∈ l.positions[i]?, V.Passes key x (cAt H key G V l i)
def Drawn (W : Vault p) (i : ℕ) : Prop := W.shifts (V.coins l.coin, l, i) ≠ none
/-- Each position has a pick. -/
def Full : Prop := ∀ i < l.positions.length, pickAt H key G V l i ≠ none
/-- The true numbers. -/
def numbers : List Long := (List.range l.positions.length).map (dAt H key G V l)
/-- The marks of a signer that holds the list. -/
def marks (m : Item → Option Mark) (y : Item) : Option Mark := if y ∈ l.all then some (.listed l.coin) else m y
def viewAt (counts : List ℕ) : View p := ⟨l, some (V.coins l.coin), if counts = [] then [] else numbers H key G V l, counts⟩
/-- The memory of signer j on the list, after List and after later requests. -/
def Listed (B₀ B : Book p) (j : p.Party) : Prop :=
  B.lists j l.coin = some { view := { list := l } } ∧ B.mark j = marks l (B₀.mark j) ∧ ({ list := l } : View p) ∈ B.called j
def Local (B₀ B : Book p) (counts : List ℕ) (j : p.Party) : Prop :=
  B.lists j l.coin = some ⟨viewAt H key G V l counts, (List.range l.positions.length).map (cAt H key G V l)⟩ ∧ B.mark j = marks l (B₀.mark j)
/-- The record of the list, after List and after Number. -/
def Opened (B : Book p) : Prop := B.records l.coin = some { list := l, toss := V.coins l.coin }
def Noted (B : Book p) (ready asked : ℕ) (passed : Option ℕ) : Prop := ∃ t : Prop, t ∧ B.records l.coin =
  some ⟨l, V.coins l.coin, (List.range l.positions.length).map fun i => (cAt H key G V l i, dAt H key G V l i), t, ready, asked, passed⟩
/-- What serving the list leaves alone. -/
structure Frame (S : Finset p.Party) (B₀ B : Book p) : Prop where
  (key : B.key = B₀.key) (took : B.took = B₀.took) (mark : ∀ j ∉ S, B.mark j = B₀.mark j)
/-- The book before the list. -/
structure Ready (C : Finset p.Party) (B : Book p) : Prop where
  key : B.key = some key.pub
  form : #l.signers = p.T ∧ l.positions ≠ [] ∧ l.positions.length ≤ p.most ∧ l.items.Nodup
  some : (l.signers \ C).Nonempty
  free : ∀ j ∈ l.signers \ C, (∀ y ∈ l.all, B.mark j y = .some .free) ∧ ∀ x ∈ l.positions, B.took j x.attempt = x.commit

variable {H key G V l} {C : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ B : Book p} {W : Vault p}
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
theorem numbers_run (xs : List (Position × Chal)) (W : Vault p) :
    lawWith (steered H key G g) (List.mapM (β := Long) (fun x => vault (.number x.1.attempt x.1.kit x.2)) xs) W =
      PMF.pure (xs.map fun x => statistic key.2 (W.nonces x.1.attempt) x.2 + (W.kits x.1.kit).mask, W) :=
  law_mapM (fun x => by rw [law_vault]; simp only [steered, beside, Vault.answer]; rfl) xs
theorem filterMap_picks {is : List ℕ} (h : none ∉ is.map (pickAt H key G V l)) :
    (is.map (pickAt H key G V l)).filterMap id = is.map (cAt H key G V l) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 (Ne.symm h.1)
    simp only [List.map_cons, e, List.filterMap_cons_some (show id (some c) = some c from rfl), ih h.2, cAt, Option.getD_some]

theorem zip_all {W : Vault p} (n : W.nonces = V.nonces) (k : W.kits = V.kits) :
    (l.positions.zip ((List.range l.positions.length).map (cAt H key G V l))).map
      (fun x => statistic key.2 (W.nonces x.1.attempt) x.2 + (W.kits x.1.kit).mask) = numbers H key G V l := by
  refine List.ext_getElem (by simp [numbers]) fun i h1 h2 => ?_
  have : i < l.positions.length := by simpa [numbers] using h2
  simp [numbers, dAt, List.getElem?_eq_getElem this, n, k]

theorem Frame.refl (S) (B : Book p) : Frame S B B := ⟨rfl, rfl, fun _ _ => rfl⟩
theorem Frame.marks {S j} (h : Frame S B₀ B) (hj : j ∈ S) {B' : Book p} (k : B'.key = B.key) (t : B'.took = B.took)
    (m : ∀ i ≠ j, B'.mark i = B.mark i) : Frame S B₀ B' :=
  ⟨k.trans h.key, t.trans h.took, fun i hi => (m i (ne_of_mem_of_not_mem hj hi).symm).trans (h.mark i hi)⟩

/-- Step 1. -/
theorem list_round (h : Ready key l C B₀) : All H key C Q G g ((l.signers \ C).toList.mapM fun j => ask (.list j l)) (B₀, V) fun o s =>
    s.2 = V ∧ Frame (l.signers \ C) B₀ s.1 ∧ (∀ j ∈ l.signers \ C, Listed l B₀ s.1 j) ∧ Opened V l s.1 ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD default = V.coins l.coin := by
  let S := l.signers \ C
  refine (All.mapM (Inv := fun d o s => s.2 = V ∧ Frame S B₀ s.1 ∧ (∀ j ∈ d, Listed l B₀ s.1 j) ∧
      (∀ j ∉ d, s.1.mark j = B₀.mark j) ∧ ((∀ j ∈ S, j ∈ d) → Opened V l s.1 ∧
      l.msg ∈ s.1.signed ∧ (o.getLastD none).join.getD default = V.coins l.coin)) S.toList [] [] (fun d j rest o t e i => ?_)
    ⟨rfl, .refl _ _, by simp, fun _ _ => rfl, fun a => absurd (a _ h.some.choose_spec) (by simp)⟩).mono
    fun o s i => ⟨i.1, i.2.1, fun j hj => i.2.2.1 j (mem_toList.2 hj), by simpa using i.2.2.2.2 fun j hj => mem_toList.2 hj⟩
  obtain ⟨hj, hd, hr, mem, -⟩ := split_toList e
  obtain ⟨B, W⟩ := t
  obtain ⟨rfl, fr, loc, rest', -⟩ := i
  have m : B.mark j = B₀.mark j := rest' j hd
  obtain ⟨f2, f3⟩ := h.free j hj
  refine .ask (fr.key.trans h.key) fun r hr' => ?_
  simp only [Book.act] at hr'
  rw [if_pos ⟨h.form.1, (mem_sdiff.1 hj).1, h.form.2.1, h.form.2.2.1, h.form.2.2.2, m ▸ f2, fr.took ▸ f3⟩] at hr'
  set B' := (B.setMarks j _).send j l.coin { view := { list := l } } with hB
  have fr' : Frame S B₀ B' := fr.marks hj rfl rfl fun i hi => update_of_ne hi ..
  have loc' : ∀ i ∈ d ++ [j], Listed l B₀ B' i := fun i hi => by
    rcases List.mem_append.1 hi with hi | hi
    · have e : i ≠ j := fun e => hd (e ▸ hi)
      simpa only [Listed, hB, Book.send, Book.setMarks, update_of_ne e] using loc i hi
    · obtain rfl := List.mem_singleton.1 hi
      exact ⟨by simp [hB, Book.send], by simp only [hB, Book.send, Book.setMarks, update_self, m]; rfl, by simp [hB, Book.send]⟩
  have rest'' : ∀ i ∉ d ++ [j], B'.mark i = B₀.mark i := fun i hi => by
    simp only [List.mem_append, List.mem_singleton, not_or] at hi
    simpa only [hB, Book.send, Book.setMarks, update_of_ne hi.2] using rest' i hi.1
  split_ifs at hr' with ag
  · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr'
    rw [law_vault] at hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
    exact ⟨rfl, ⟨fr'.key, fr'.took, fr'.mark⟩, loc', rest'', fun _ => ⟨by simp [Opened, Book.note], by simp, by simp⟩⟩
  · rw [mem_lawWith_pure.1 hr']
    exact ⟨rfl, fr', loc', rest'', fun a => absurd (fun i hi => (loc' i (a i hi)).2.2) ag⟩

/-- What a signer does at step 2, up to its picks. -/
theorem number_picks {j : p.Party} (lj : B.lists j l.coin = some { view := { list := l } }) {r}
    (hr : r ∈ (lawWith (steered H key G g) (B.act C Q key.pub (.number j l.coin (V.coins l.coin))) W).support) :
    ∃ U : Vault p, Keeps G (B, W) (B, U) ∧ (∀ i < l.positions.length, Drawn V l U i) ∧
      if Full H key G V l then
        let o : Open p := ⟨viewAt H key G V l [], (List.range l.positions.length).map (cAt H key G V l)⟩; let B' := B.send j l.coin o
        r ∈ (lawWith (steered H key G g) ((B.records l.coin).elim (pure (some (o, none), B')) fun r => if B'.Agreed C o.view then do
          let D : List Long ← (l.positions.zip o.chals).mapM fun x => vault (.number x.1.attempt x.1.kit x.2)
          pure (some (o, some D), B'.note l.coin { r with numbers := o.chals.zip D, true := V.coins l.coin = r.toss })
          else pure (some (o, none), B') : Code p (Option (Open p × Option (List Long)) × Book p)) U).support
      else r = ((none, B.leave j l.coin fun _ => False), U) := by
  simp only [Book.act, lj, Option.elim_some, if_true] at hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e1, dr⟩ := picks_run _ (fun i hi => List.mem_range.1 hi) _ y hy
  refine ⟨y.2, quiet_keeps B (only_mapM (pick_quiet _ _ _) _) _ y hy, fun i hi => dr i (List.mem_range.2 hi), ?_⟩
  have full : Full H key G V l ↔ none ∉ (List.range l.positions.length).map (pickAt H key G V l) := by simp [Full]
  rw [e1] at hr
  split_ifs with f
  · rw [if_neg (full.1 f), filterMap_picks (full.1 f)] at hr
    exact hr
  · rw [if_pos (not_not.1 (mt full.2 f))] at hr
    exact mem_lawWith_pure.1 hr

end LargeTables.Signer.Honest
