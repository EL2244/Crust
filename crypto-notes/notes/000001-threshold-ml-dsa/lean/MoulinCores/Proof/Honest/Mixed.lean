import MoulinCores.Proof.Honest.Tidy

/-! # A further kit, and an attempt that ends before Release -/
noncomputable section
namespace MoulinCores.Honest
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} (v : Choices p) (S : Finset p.Party)

def kitAt (n : ℕ) : Adversary p Unit := do batch v S n .kits; let _ ← ask (.act n (.kit 0 v.pool)); all S n (.pass · fun _ => v.points)
def stageWith (n : ℕ) (κ : Name) : Adversary p Unit := do
  let r ← S.toList.mapM fun j => (·.getD (0, none)) <$> ask (.act n (.open 0 j κ))
  all S n (.tell 0 · (r.map (·.1)).sum ((r.getLastD (0, none)).2.elim 0 (·.1)))
/-- The first attempt after Top. -/
def broken (opened : ℕ) (w : High) : Adversary p Unit := do all S 2 (.hear 0 · w); (List.range opened).forM fun _ => stageWith S 2 (3, 0)

variable {v S} {H : Bytes → Out} {key : Key} {N : Counts} {k : Public} {C : Finset p.Party}
theorem seg_kitAt {n : ℕ} (hn : n ≠ 1) {B : Book p} (hk : B.key = some k) (sp : B.spoiled = ∅) (t : Tidy B) (hr : B.requests.length = n)
    (hu : ∑ j ∈ hon v C, v.points.unit j = 1) :
    ∃ B', Seg H key N C (kitAt v (hon v C) n) B B' (call (Ask.kit (n, 0) v.pool)) ∧
      B' = { B with requests := B.requests ++ [req v .kits], status := B'.status, held := B'.held, phase := B'.phase, made := B'.made, splits := B'.splits } ∧
      B.made ⊆ B'.made ∧ B'.splits 1 = B.splits 1 ∧ ∀ j ∈ hon v C, B'.phase j = B.phase j ∧
        ∀ y, y ≠ .kit (n, 0) → B.held j y ≠ some (.locked n) → B'.held j y = B.held j y := by
  let G (m : Set (Item p)) (B' : Book p) : Prop :=
    B' = { B with requests := B.requests ++ [req v .kits], status := B'.status, held := B'.held, phase := B'.phase, made := m, splits := B'.splits } ∧
      B'.splits 1 = B.splits 1 ∧ ∀ j ∈ hon v C, B'.phase j = B.phase j ∧ ∀ y, y ≠ .kit (n, 0) → B.held j y ≠ some (.locked n) → B'.held j y = B.held j y
  have at' {m B'} (g : G m B') : B'.requests[n]? = some (req v .kits) := by rw [g.1, ← hr]; simp
  have new (y : Item p) : (req v .kits).New n y ↔ y = .kit (n, 0) := by simp [Request.New, req]
  obtain ⟨B₁, i₁, s₁⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ => G B.made) (·.status n = .idle) (·.status n = .joined))
    (f := fun j => ask (.act n (.join j)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B' e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      refine ⟨_, ?_, seg_join (k := k) (g := .kits) (by rw [i.1.1]; exact hk) (at' i.1) hj ((i.2 j hj).2 hd) fun y h => absurd h (not_carries (by simp) y)⟩
      refine i.next ⟨by simp only [Book.setStatus, Book.mark]; rw [i.1.1], i.1.2.1, fun l hl => ⟨(i.1.2.2 l hl).1, fun y a b => ?_⟩⟩
        (by simp [loc, Book.setStatus]) fun l hl => by rw [loc_setStatus _ hl, loc_mark _ hl]
      rw [← (i.1.2.2 l hl).2 y a b]
      by_cases e : l = j <;> simp [Book.setStatus, Book.mark, e, not_carries])
    (B := { B with requests := B.requests ++ [req v .kits] }) (.start ⟨rfl, rfl, fun _ _ => ⟨rfl, fun _ _ _ => rfl⟩⟩ fun l _ => (t n hr.le).1 l)
  obtain ⟨g₁, l₁⟩ := i₁.done
  have s₂ : Seg H key N C (ask (.act n (.kit 0 v.pool))) B₁ { B₁ with made := insert (.kit (n, 0)) B₁.made } (some <$> call (Ask.kit (n, 0) v.pool)) := by
    refine .one ?_
    rw [step_act (k := k) (by rw [g₁.1]; exact hk) (at' g₁), Book.act]
    refine (if_pos ⟨fun j hj => ne_idle (l₁ j hj) (by simp), (new _).2 rfl, fun e => ?_⟩).trans (by simp only [Functor.map_map])
    rw [g₁.1] at e; exact (t n hr.le).2.1 _ e rfl
  obtain ⟨B₃, i₃, s₃⟩ := Seg.forM (H := H) (key := key) (N := N) (C := C)
    (Inv := Round (hon v C) (fun _ => G (insert (.kit (n, 0)) B.made)) (·.status n = .joined) (·.status n = .passed))
    (f := fun j => ask (.act n (.pass j fun _ => v.points)) >>= fun _ => pure ()) (g := fun _ => pure ()) (hon v C).toList []
    (fun d j rest B' e i => by
      obtain ⟨hj, hd, -⟩ := split_toList e
      refine ⟨_, ?_, seg_pass (k := k) (g := .kits) (by rw [i.1.1]; exact hk) (at' i.1) ((i.2 j hj).2 hd) (fun l hl => ?_) (by rw [i.1.1]; exact sp)
        (fun y h => ?_) (by simp) hu⟩
      · refine i.next ⟨by simp only [Book.pass, Book.setStatus]; rw [i.1.1], by simpa [update_of_ne hn.symm] using i.1.2.1,
          fun l hl => ⟨?_, fun y a b => ?_⟩⟩ (by simp [loc, Book.pass, Book.setStatus]) fun l hl => loc_pass _ hl _ _
        · rw [← (i.1.2.2 l hl).1]
          by_cases e : l = j <;> simp [Book.pass, e, show (req v .kits).program = .kits from rfl]
        · have := (i.1.2.2 l hl).2 y a b
          by_cases e : l = j
          · subst e; simp [Book.pass, new, a, b, this, show (req v .kits).program = .kits from rfl]
          · simpa [Book.pass, e] using this
      · exact (i.either l hl).elim (fun h => ne_idle h (by simp)) fun h => ne_idle h (by simp)
      · rw [i.1.1, (new y).1 h]; simp)
    (B := { B₁ with made := insert (.kit (n, 0)) B₁.made }) (.start ⟨by rw [g₁.1], g₁.2⟩ l₁)
  obtain ⟨g₃, -⟩ := i₃.done
  rw [forM_pure] at s₁ s₃
  refine ⟨B₃, ?_, by rw [g₃.1], by rw [g₃.1]; exact Set.subset_insert _ _, g₃.2⟩
  have : Seg H key N C (kitAt v (hon v C) n) B B₃ _ := ((seg_propose (req v .kits) B).skip s₁).skip (s₂.bind fun _ => s₃)
  simpa only [bind_map_left, bind_pure_unit] using this

/-- The item is bound to the first attempt, or free. -/
def Unspent (x : Loc p) (y : Item p) : Prop := x.held y = some (.bound (2, 0)) ∨ x.held y = some .free
/-- A signer in the first attempt: it stands before a stage up to `a` or after a stage under `b`, and the blocks from stage `c` on are unspent. -/
def Mid (a b c : ℕ) (x : Loc p) : Prop := x.held (.kit (0, 0)) = some .free ∧ Unspent x (.nonce (1, 0)) ∧
  (∀ s, c ≤ p.stage s → Unspent x (.block ((2, 0), s))) ∧
  ∀ u, (∀ s, x.phase (2, 0) = some (.before s, u) → s ≤ a) ∧ ∀ s, x.phase (2, 0) = some (.after s, u) → s < b
theorem Mid.mono {a b c a' b' c' : ℕ} {x : Loc p} (h : Mid a b c x) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : Mid a' b' c' x :=
  ⟨h.1, h.2.1, fun s e => h.2.2.1 s (hc.trans e), fun u => ⟨fun s e => ((h.2.2.2 u).1 s e).trans ha, fun s e => ((h.2.2.2 u).2 s e).trans_le hb⟩⟩
theorem Mid.close {a b c : ℕ} {B : Book p} {j : p.Party} (h : Mid a b c (loc B j)) : Mid a b c (loc (B.close j (2, 0)) j) := by
  have u (y) (h : Unspent (loc B j) y) : Unspent (loc (B.close j (2, 0)) j) y := by
    rcases h with h | h <;> simp only [loc] at h <;> simp [Unspent, loc, Book.close, Book.mark, Book.setPhase, h]
  refine ⟨?_, u _ h.2.1, fun s e => u _ (h.2.2.1 s e), fun u => by simp [loc, Book.close, Book.setPhase]⟩
  have := h.1; simp only [loc] at this; simp [loc, Book.close, Book.mark, Book.setPhase, this]
variable (v C) in
/-- The book while the first attempt runs. -/
def Along (B₀ : Book p) (a b c : ℕ) (B : Book p) : Prop :=
  (B = { B₀ with opens := B.opens, held := B.held, phase := B.phase } ∧ ∀ x, x ≠ (2, 0) → B.opens x = B₀.opens x) ∧ ∀ j ∈ hon v C, Mid a b c (loc B j)
variable {B₀ : Book p} {a b c : ℕ}
theorem Along.mono {a' b' c' : ℕ} {B : Book p} (h : Along v C B₀ a b c B) (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') : Along v C B₀ a' b' c' B :=
  ⟨h.1, fun j hj => (h.2 j hj).mono ha hb hc⟩
theorem Along.one {B B' : Book p} (h : Along v C B₀ a b c B) (j : p.Party) (e : B' = { B with opens := B'.opens, held := B'.held, phase := B'.phase })
    (o : ∀ x, x ≠ (2, 0) → B'.opens x = B.opens x) (hj : Mid a b c (loc B j) → Mid a b c (loc B' j)) (hl : ∀ l, l ≠ j → loc B' l = loc B l) :
    Along v C B₀ a b c B' :=
  ⟨⟨by rw [e, h.1.1], fun x hx => (o x hx).trans (h.1.2 x hx)⟩, fun l m => by
    by_cases c : l = j
    · subst c; exact hj (h.2 l m)
    · rw [hl l c]; exact h.2 l m⟩
theorem Along.close {B : Book p} (h : Along v C B₀ a b c B) (j : p.Party) : Along v C B₀ a b c (B.close j (2, 0)) :=
  h.one j rfl (fun _ _ => rfl) Mid.close fun _ hl => loc_close B hl _
theorem Along.phase {B : Book p} (h : Along v C B₀ a b c B) (j : p.Party) {ph : Phase} (u : View) (ha : ∀ s, ph = .before s → Mid a b c (loc B j) → s ≤ a)
    (hb : ∀ s, ph ≠ .after s) : Along v C B₀ a b c (B.setPhase j (2, 0) (some (ph, u))) :=
  h.one j rfl (fun _ _ => rfl) (fun m => ⟨m.1, m.2.1, m.2.2.1, fun u' => ⟨fun s e => ha s (by simp [loc, Book.setPhase] at e; exact e.1) m,
    fun s e => absurd (by simp [loc, Book.setPhase] at e; exact e.1) (hb s)⟩⟩) fun _ hl => loc_setPhase B hl _ _

section
variable (hk : B₀.key = some k) (hr : B₀.requests[2]? = some (req v .attempts))
include hk hr
theorem stays_act {x : Act p} (h : ∀ B, Along v C B₀ a b c B → Leaves (fun o => Along v C B₀ a b c o.2) (B.act C N k.pk 2 (req v .attempts) x)) :
    Stays H key N C (Along v C B₀ a b c) (ask (.act 2 x)) := .call fun B i => by
  rw [step_act (k := k) (r := req v .attempts) (by rw [i.1.1]; exact hk) (by rw [i.1.1]; exact hr)]; exact h B i
theorem stays_hear (j : p.Party) (w : High) : Stays H key N C (Along v C B₀ a b c) (ask (.act 2 (.hear 0 j w))) := stays_act hk hr fun B i => by
  simp only [Book.act]; split
  · simp only [Leaves.bind_iff, Leaves.hash_iff, Leaves.pure_iff, digest, challengeOf, bind_assoc, pure_bind]
    intros; split_ifs
    · exact i.phase j _ (fun s e _ => by cases e; exact Nat.zero_le _) nofun
    · exact i.close j
  · exact i
theorem stays_tell (hb : b ≤ a) (j : p.Party) (ψ D) : Stays H key N C (Along v C B₀ a b c) (ask (.act 2 (.tell 0 j ψ D))) := stays_act hk hr fun B i => by
  simp only [Book.act]; split
  · rename_i s u e
    simp only [Leaves.pure_iff]; split_ifs
    · exact i.phase j _ nofun nofun
    · exact i.phase j _ (fun s' e' m => by cases e'; exact ((m.2.2.2 u).2 s e).trans_le hb) nofun
    · exact i.close j
  · exact i
theorem stays_open (hb : a < b) (hc : a < c) (j : p.Party) : Stays H key N C (Along v C B₀ a b c) (ask (.act 2 (.open 0 j (3, 0)))) :=
  stays_act hk hr fun B i => by
    simp only [Book.act]; split
    · rename_i s u e
      have done (u' : View) (o) : Along v C B₀ a b c { (B.mark j (fun y => (∃ b, p.stage b = s ∧ y = .block ((req v .attempts).blockAt 2 0 b)) ∨
          s = p.last ∧ y = .kit (3, 0)) .spent).setPhase j (2, 0) (some (.after s, u')) with opens := update B.opens (2, 0) o } := by
        refine i.one j rfl (fun x hx => update_of_ne hx _ _) (fun m => ?_) fun l hl => (loc_setPhase _ hl _ _).trans (loc_mark B hl _ _)
        have le := (m.2.2.2 u).1 s e
        refine ⟨by simpa [loc, Book.setPhase, Book.mark] using m.1, by simpa [Unspent, loc, Book.setPhase, Book.mark] using m.2.1, fun t ht => ?_,
          fun u'' => ⟨fun s' e' => by simp [loc, Book.setPhase] at e', fun s' e' => by simp [loc, Book.setPhase] at e'; omega⟩⟩
        have := m.2.2.1 t ht
        simp only [Unspent, loc, Book.setPhase, Book.mark, update_self] at this ⊢
        rwa [if_neg]
        rintro (⟨b', x, y⟩ | ⟨-, y⟩)
        · obtain rfl : t = b' := congrArg Prod.snd (Item.block.inj y); omega
        · cases y
      simp only [Leaves.ite_iff, Leaves.map_iff, Leaves.pure_iff, Leaves.bind_iff]
      exact ⟨fun _ => .vault fun _ => ⟨fun _ => .vault fun _ => .vault fun _ => done _ _, fun _ => done _ _⟩, fun _ => i⟩
    · exact i
theorem broken_ends (opened : ℕ) (w : High) {B : Book p} (i : Along v C B₀ 0 0 0 B) (V : Vault p) :
    ∀ r ∈ (lawWith (host H key N C) (broken (hon v C) opened w) (B, V)).support, Along v C B₀ opened opened opened r.2.1 := by
  intro r h₀
  obtain ⟨x, hx, hr'⟩ := mem_lawWith_seq.1 h₀
  have := Stays.forM (fun j => (stays_hear hk hr j w).bind fun _ => .pure _) _ B V i x hx
  clear hx h₀; induction opened generalizing r with
  | zero => rw [mem_lawWith_pure.1 hr']; exact this
  | succ n ih =>
    rw [List.range_succ, List.forM_eq_forM, List.forM_append] at hr'
    obtain ⟨y, hy, hr'⟩ := mem_lawWith_seq.1 hr'
    obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr'
    rw [mem_lawWith_pure.1 hr']
    obtain ⟨o, ho, hz⟩ := mem_lawWith_seq.1 hz
    have a := Stays.mapM (fun j => (stays_open hk hr n.lt_succ_self n.lt_succ_self j).bind fun _ => .pure _) _ _ _
      ((ih y hy).mono le_rfl n.le_succ n.le_succ) o ho
    exact Stays.forM (fun j => (stays_tell hk hr le_rfl j _ _).bind fun _ => .pure _) _ _ _ (a.mono n.le_succ le_rfl le_rfl) z hz
end
theorem keeps_broken (opened : ℕ) (w : High) : Keeps H key N C (broken S opened w) :=
  .bind (keeps_all 2 fun _ => by trivial) fun _ => .forM (fun _ => .bind (.mapM (fun _ => .map (.act 2 (by trivial)) _) _) fun _ =>
    keeps_all 2 fun _ => by trivial) _

end MoulinCores.Honest
