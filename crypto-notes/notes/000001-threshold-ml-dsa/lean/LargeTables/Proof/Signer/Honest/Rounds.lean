import LargeTables.Proof.Signer.Honest.Steps

/-! # One list: asking in order, and the showing -/
noncomputable section
namespace LargeTables.Signer.Honest
open MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal commitment Valid)
variable {p : Profile} {α : Type} {H : Bytes → Out} {key : Key} {G : Guide p} {V : Vault p} {l : Listing p}
  {C : Finset p.Party} {Q : ℕ} {g : Draws p} {B₀ : Book p} {s : Book p × Vault p}

theorem asks_late (n : Name) (m i : ℕ) : Only Late (asks (p := p) n m i) := by
  induction m generalizing i with
  | zero => trivial
  | succ m ih => exact only_bind (only_call trivial) fun _ => by split; exacts [trivial, ih _]
theorem releases_late (S : List p.Party) (n : Name) (D plan i) : Only Late (releases S n D plan i) := by
  induction plan generalizing i with
  | nil => trivial
  | cons more plan ih =>
    exact only_bind (only_forM (fun j => only_bind (show Only Late (ask (.release j n D more)) from only_call trivial) fun _ => only_pure ()) _) fun _ =>
      only_bind (asks_late ..) fun _ => by split; exacts [trivial, ih _]

variable (H key G V l) in
/-- The value that a pass releases. -/
def zAt (i : ℕ) : Vec 5 Fq := l.positions[i]?.elim 0 fun x => V.masks x.attempt + modq (scale (cAt H key G V l i) key.2.1)
theorem asks_run (hk : B₀.key = some key.pub) {counts asked n} (h : Phase H key G V l C B₀ counts asked none s) (hn : asked + n = counts.sum)
    (no : ∀ i < asked, ¬ PassAt H key G V l i) : All H key C Q G g (asks l.coin n asked) s fun o t =>
      (o = none ∧ Phase H key G V l C B₀ counts counts.sum none t ∧ ∀ i < counts.sum, ¬ PassAt H key G V l i) ∨
      ∃ i < counts.sum, o = some (i, zAt H key G V l i) ∧ PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
        Phase H key G V l C B₀ counts (i + 1) (some i) t := by
  induction n generalizing asked s with
  | zero => obtain rfl : asked = counts.sum := hn; exact .pure (.inl ⟨rfl, h, no⟩)
  | succ n ih =>
    obtain ⟨tr, htr, re⟩ := h.noted
    have a := h.le.1
    have lt : asked < l.positions.length := by omega
    have e := List.getElem?_eq_getElem lt
    have one : All H key C Q G g (ask (.ask l.coin)) s fun z t => if PassAt H key G V l asked then
        z = some (some (zAt H key G V l asked)) ∧ Phase H key G V l C B₀ counts (asked + 1) (some asked) t
        else z = some none ∧ Phase H key G V l C B₀ counts (asked + 1) none t := .ask (h.frame.key.trans hk) fun r hr => by
      simp only [Book.act, re, Option.elim_some, e, List.getElem?_map, List.getElem?_range lt, Option.map_some] at hr
      rw [if_pos ⟨by omega, trivial⟩] at hr
      obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
      rw [law_vault] at hy
      have hy := (PMF.mem_support_pure_iff _ _).1 hy
      have pa : PassAt H key G V l asked ↔ (s.2.kits l.positions[asked].kit).Passes (index (dAt H key G V l asked)) := by
        simp only [PassAt, e, Option.mem_def, Option.some.injEq, exists_eq_left', Vault.Passes, dAt, Option.elim_some, h.keeps.kits]
      have next (q) (hq : y.1.map (fun _ => asked) = q) : Phase H key G V l C B₀ counts (asked + 1) q (s.1.note l.coin
          ⟨l, V.coins l.coin, (List.range l.positions.length).map fun i => (cAt H key G V l i, dAt H key G V l i), tr, counts.sum, asked + 1,
            y.1.map fun _ => asked⟩, y.2) := by
        rw [hy]
        exact ⟨{ h.keeps with }, ⟨h.frame.key, h.frame.took, h.frame.mark⟩, h.loc, ⟨tr, htr, by simp [Book.note, ← hq, hy]⟩, h.le, h.drawn⟩
      split_ifs with c
      · have : y.1 = some (zAt H key G V l asked) := by rw [hy]; simp only [if_pos (pa.1 c), zAt, e, Option.elim_some, h.keeps.masks]
        exact ⟨congrArg some this, next _ (by rw [this]; rfl)⟩
      · have : y.1 = none := by rw [hy]; exact if_neg (mt pa.2 c)
        exact ⟨congrArg some this, next _ (by rw [this]; rfl)⟩
    refine one.bind fun z t i => ?_
    split_ifs at i with c
    · rw [i.1]; exact .pure (.inr ⟨asked, by omega, rfl, c, no, i.2⟩)
    · rw [i.1]; exact ih i.2 (by omega) fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (no j) (· ▸ c)

variable (H key G V l C B₀) in
/-- The list has stopped at the pass i. -/
def Stopped (i : ℕ) (t : Book p × Vault p) : Prop := PassAt H key G V l i ∧ (∀ i' < i, ¬ PassAt H key G V l i') ∧
  ∃ counts : List ℕ, i < counts.sum ∧ Phase H key G V l C B₀ counts (i + 1) (some i) t
theorem releases_run (hk : B₀.key = some key.pub) (ne : (l.signers \ C).Nonempty) (most : l.positions.length ≤ p.most) (plan : List ℕ) {counts : List ℕ}
    (h : Phase H key G V l C B₀ counts counts.sum none s) (hm : counts.sum + plan.sum = l.positions.length)
    (no : ∀ i < counts.sum, ¬ PassAt H key G V l i) :
    All H key C Q G g (releases (l.signers \ C).toList l.coin (numbers H key G V l) plan counts.sum) s fun o t =>
      (o = none ∧ ∀ i < l.positions.length, ¬ PassAt H key G V l i ∧ Drawn V l t.2 i) ∨ ∃ i, o = some (i, zAt H key G V l i) ∧ Stopped H key G V l C B₀ i t := by
  induction plan generalizing counts s with
  | nil => exact .pure (.inl ⟨rfl, fun i hi => ⟨no i (by simp at hm; omega), h.drawn i hi⟩⟩)
  | cons count plan ih =>
    rw [List.sum_cons] at hm
    rw [releases]
    rcases Nat.eq_zero_or_pos count with rfl | h0
    · refine (release_idle (h.frame.key.trans hk) fun j _ => next_zero ..).bind fun _ t e => ?_
      subst e
      exact ih h (by omega) no
    · have sum : (counts ++ [count]).sum = counts.sum + count := by simp
      refine (release_round hk ne most h h0 (by omega)).bind fun _ t i => (asks_run hk i sum.symm no).bind fun x u j => ?_
      rcases j with ⟨rfl, j, no⟩ | ⟨k, a, rfl, b, c, j⟩
      · exact sum ▸ ih j (by omega) no
      · exact .pure (.inr ⟨k, rfl, b, c, _, a, j⟩)
/-- After a close at step 2 nothing is released. -/
theorem releases_closed (hk : B₀.key = some key.pub) (h : Closed V l C B₀ s) (D plan i) :
    All H key C Q G g (releases (l.signers \ C).toList l.coin D plan i) s fun o _ => o = none := by
  have none' (n i) : All H key C Q G g (asks l.coin n i) s fun o t => o = none ∧ t = s := by
    induction n generalizing i with
    | zero => exact .pure ⟨rfl, rfl⟩
    | succ n ih =>
      refine All.bind (M := fun z t => z = none ∧ t = s) (.ask (h.1.trans hk) fun r hr => ?_) fun z t ⟨a, b⟩ => by subst a b; exact ih _
      have re : s.1.records l.coin = _ := h.2.2
      simp only [Book.act, re, Option.elim_some, List.getElem?_nil] at hr
      split at hr
      · next e => cases e
      · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, rfl⟩
  induction plan generalizing i with
  | nil => exact .pure rfl
  | cons count plan ih =>
    rw [releases]
    refine (release_idle (h.1.trans hk) fun j hj => by simp only [Book.next, h.2.1 j (mem_toList.1 hj), Option.bind_none]).bind fun _ t e => ?_
    subst e
    exact (none' _ _).bind fun z u ⟨a, b⟩ => by subst a b; exact ih _

variable (l) in
/-- The marks after the showing on position i. -/
def after (i : ℕ) (m : Item → Option Mark) (y : Item) : Option Mark :=
  if marks l m y = some (.listed l.coin) then some (if ∃ x ∈ l.positions.drop (i + 1), y = .attempt x.attempt then .free else .spent) else marks l m y
theorem reclaim_round (hk : B₀.key = some key.pub) {i : ℕ} (h : Stopped H key G V l C B₀ i s) :
    All H key C Q G g ((l.signers \ C).toList.forM fun j => ask (.reclaim j l.coin i)) s fun _ t => t.2 = s.2 ∧
      Frame (l.signers \ C) B₀ t.1 ∧ (p.chain → ∀ j ∈ l.signers \ C, t.1.mark j = after l i (B₀.mark j)) := by
  obtain ⟨-, -, counts, hi, h⟩ := h
  obtain ⟨tr, -, re⟩ := h.noted
  refine (All.forM (Inv := fun d t => t.2 = s.2 ∧ Frame (l.signers \ C) B₀ t.1 ∧ t.1.records = s.1.records ∧ ∀ j ∈ l.signers \ C,
      if j ∈ d then p.chain → t.1.mark j = after l i (B₀.mark j) else t.1.mark j = s.1.mark j ∧ t.1.lists j = s.1.lists j) _ []
    (fun d j rest t e x => ?_) ⟨rfl, h.frame, rfl, by simp⟩).mono fun _ t x => ⟨x.1, x.2.1, fun ch j hj => by
      have := x.2.2.2 j hj
      simp only [List.nil_append, mem_toList, hj, if_true] at this
      exact this ch⟩
  obtain ⟨hj, hd, -⟩ := split_toList e
  obtain ⟨a, fr, rc, m⟩ := x
  have mj := m j hj
  rw [if_neg hd] at mj
  refine .ask (fr.key.trans hk) fun r hr => ?_
  simp only [Book.act] at hr
  rw [mem_lawWith_pure.1 hr]
  have other (i' : p.Party) (hi' : i' ∈ l.signers \ C) (c : i' ≠ j) {u : Book p} (e1 : u.mark i' = t.1.mark i') (e2 : u.lists i' = t.1.lists i') :
      if i' ∈ d ++ [j] then p.chain → u.mark i' = after l i (B₀.mark i') else u.mark i' = s.1.mark i' ∧ u.lists i' = s.1.lists i' := by
    simpa only [List.mem_append, List.mem_singleton, c, or_false, e1, e2] using m i' hi'
  dsimp only
  split_ifs with go
  · refine ⟨a, fr.marks hj rfl rfl fun i hi => update_of_ne hi .., rc, fun i' hi' => ?_⟩
    by_cases c : i' = j
    · subst c
      rw [if_pos (by simp)]
      intro ch
      obtain ⟨l1, l2⟩ := h.loc (.inl ch) i' hj
      simp only [Book.free, Book.leave, Book.setMarks, update_self, mj.1, mj.2, l1, l2]
      funext y; simp only [after, viewAt, Option.mem_def, Option.some.injEq, exists_eq_left']; congr
    · exact other i' hi' c (update_of_ne c ..) (update_of_ne c ..)
  · refine ⟨a, fr, rc, fun i' hi' => ?_⟩
    by_cases c : i' = j
    · subst c
      rw [if_pos (by simp)]
      exact fun ch => absurd ⟨_, (congrFun mj.2 _).trans (h.loc (.inl ch) i' hj).1, hi, _, (congrFun rc _).trans re, rfl, rfl⟩ go
    · exact other i' hi' c rfl rfl

theorem firstAdmitted_eq (c : Fin 16 → Chal) : firstAdmitted c = (firstRank c).map c := by
  rw [firstAdmitted, firstRank, List.find?_map]; rfl
variable (H key G V l) in
/-- The position and the rank of the pick. -/
def Chosen (i : ℕ) (x : Position) (j : Fin 16) : Prop := l.positions[i]? = some x ∧ firstRank (chalAt H key l x (plusAt G V l i)) = some j
theorem Chosen.c {i x j} (h : Chosen H key G V l i x j) : cAt H key G V l i = chalAt H key l x (plusAt G V l i) j := by
  simp [cAt, pickAt, h.1, firstAdmitted_eq, h.2]
theorem chosen_of {i} (h : pickAt H key G V l i ≠ none) : ∃ x j, Chosen H key G V l i x j := by
  obtain ⟨c, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨x, a, b⟩ := Option.bind_eq_some_iff.1 e
  rw [firstAdmitted_eq] at b
  obtain ⟨j, b, -⟩ := Option.map_eq_some_iff.1 b
  exact ⟨x, j, a, b⟩
theorem law_accepts (pk : PK) (m : Bytes) (σ : Sig) (s) : ∃ b : Prop, lawWith (host H key C Q G g) (accepts hashed 55 pk m σ) s = PMF.pure (b, s) ∧
    (b ↔ Valid H pk m σ) := by
  have e : (accepts hashed 55 pk m σ : Adversary p Prop) = (accepts call 55 pk m σ : Common.P Prop).via hashed := by simp [via_accepts']
  refine ⟨_, by rw [e, law_via law_hashed]; simp only [accepts, verify, recompute, digest]; exact PMF.pure_map _ _, ?_⟩
  simp only [Valid, accepts, verify, recompute, digest, pure_bind]
  exact ⟨fun h => congrArg pure (eq_true h), fun h => of_eq_true (Prog.ret.inj h)⟩

theorem All.det {β : Type} {m : Adversary p β} {f : β → Adversary p α} {b : β} {P} (h : lawWith (host H key C Q G g) m s = PMF.pure (b, s))
    (h' : All H key C Q G g (f b) s P) : All H key C Q G g (m >>= f) s P := fun r hr => by
  rw [lawWith_seq, h, PMF.pure_bind] at hr; exact h' r hr

end LargeTables.Signer.Honest
