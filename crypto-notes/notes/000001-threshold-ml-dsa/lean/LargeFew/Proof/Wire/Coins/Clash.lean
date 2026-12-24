import LargeFew.Proof.Wire.Coins.Birthday

/-! # Seeds that pass against the gate need a collision -/
noncomputable section
namespace LargeFew.Wire.Coins'
open Common Finset Function Classical Toss
open scoped ENNReal
variable {p : Profile} {R : Rings p} {C : Finset p.Helper} (Cs : Finset p.Signer)

abbrev trio (l : Listing p) (i : p.Signer) : p.Signer × ℕ × ℕ := (i, l.coin.1.salt i, l.coin.2)
abbrev sealOf (l : Listing p) (i : p.Signer) : Table R := .seal i (l.coin.1.salt i) l.coin.2
abbrev hashOf (l : Listing p) (i : p.Signer) (e : Word) : Table R := hc i (l.coin.1.salt i) l.coin.2 e
/-- Why a barred signer does not pass. -/
def Doomed (B : Rec p) (T : Cells R) (G : Aims p) (l : Listing p) (b : p.Signer) : Prop :=
  (∃ c, T (sealOf l b) = some c ∧ c ≠ l.root b) ∨ (∃ i ∈ l.signers ∩ Cs, (i, l.coin.1.salt i, l.coin.2, l.root i) ∈ G) ∨
    (∃ l' e, B.left (trio l b) = some (l', e) ∧ l' ≠ l) ∨ ∃ e, T (hashOf l b e) = some (l.root b)
structure Inv (B : Rec p) (M : Coins p) (T : Cells R) (G : Aims p) : Prop where
  set : ∀ j n i e c, M.set (j, n, i, e) = some c → (∃ l, B.left (j, n, i) = some (l, e)) ∧ T (.seal j n i) = some c
  left : ∀ j n i l e, B.left (j, n, i) = some (l, e) → M.set (j, n, i, e) ≠ none ∧ j ∈ l.signers \ Cs ∧ #l.signers = p.T
  logged : ∀ j n i e c, T (hc j n i e) = some c → M.log (j, n, i, c) ≠ none
  log : ∀ j n i c e, M.log (j, n, i, c) = some e → j ∈ Cs → T (hc j n i e) = some c
  barred : ∀ l b, B.barred l = some b → Doomed Cs B T G l b
  settled : ∀ l e, B.settled l = some e → ∀ i, (i ∉ l.signers → e i = 0) ∧
    (i ∈ l.signers \ Cs → B.left (trio l i) = some (l, e i) ∧ T (sealOf l i) = some (l.root i)) ∧ (i ∈ l.signers ∩ Cs → T (hashOf l i (e i)) = some (l.root i))
variable {Cs} {B B' : Rec p} {M M' : Coins p} {T T' : Cells R} {G G' : Aims p}
theorem Doomed.next {l b} (h : Doomed Cs B T G l b) (a : Grows T T') (g : G ⊆ G') (e : ∀ t y, B.left t = some y → B'.left t = some y) : Doomed Cs B' T' G' l b :=
  h.imp (fun ⟨c, u, w⟩ => ⟨c, a _ _ u, w⟩) (.imp (fun ⟨i, m, u⟩ => ⟨i, m, g u⟩) (.imp (fun ⟨l', y, u, w⟩ => ⟨l', y, e _ _ u, w⟩) fun ⟨y, u⟩ => ⟨y, a _ _ u⟩))
/-- The answer c to a call, on the table after it. -/
def Got (M : Coins p) (j : p.Signer) (n i : ℕ) (e : Word) (c : Digest) (T : Cells R) : Prop :=
  M.set (j, n, i, e) = some c ∨ M.set (j, n, i, e) = none ∧ T (hc j n i e) = some c
theorem wp_read (M : Coins p) (j n i e) (T : Cells R) : Wp Table.law (onCells (M.read j n i e)) T fun c T' => Got M j n i e c T' := by
  unfold Coins.read Got
  rcases M.set (j, n, i, e) with _ | c
  exacts [(Wp.call _ T).mono fun _ _ u => .inr ⟨rfl, u⟩, Wp.pure (.inl rfl)]
/-- Calls on commitments: the notes gain these calls, and the table only their cells. -/
theorem Inv.heard (h : Inv Cs B M T G) (a : Grows T T') (s : M'.set = M.set) (old : ∀ z e, M.log z = some e → M'.log z = some e)
    (new : ∀ j n i c e, M'.log (j, n, i, c) = some e → M.log (j, n, i, c) = some e ∨ Got M j n i e c T')
    (all : ∀ j n i e c, T' (hc j n i e) = some c → T (hc j n i e) = some c ∨ M'.log (j, n, i, c) ≠ none) : Inv Cs B M' T' G := by
  refine ⟨fun j n i e c u => ?_, fun j n i l e u => s ▸ h.left j n i l e u, fun j n i e c u => (all _ _ _ _ _ u).elim (fun u w => ?_) id, fun j n i c e u m => ?_,
    fun l b u => (h.barred l b u).next a (fun _ => id) fun _ _ => id, fun l e u i => ?_⟩
  · exact (h.set j n i e c (s ▸ u)).imp id (a _ _)
  · obtain ⟨y, d⟩ := Option.ne_none_iff_exists'.1 (h.logged _ _ _ _ _ u)
    rw [old _ _ d] at w; cases w
  · rcases new _ _ _ _ _ u with u | u | u
    · exact a _ _ (h.log _ _ _ _ _ u m)
    · obtain ⟨l, w⟩ := (h.set _ _ _ _ _ u).1; exact ((mem_sdiff.1 (h.left _ _ _ _ _ w).2.1).2 m).elim
    · exact u.2
  · exact (h.settled l e u i).imp id (.imp (fun w m => (w m).imp id (a _ _)) fun w m => a _ _ (w m))
theorem hear_log (M : Coins p) (j n i e c z) : (M.hear j n i e c).log z = if z = (j, n, i, c) then (M.log z).or (some e) else M.log z := by
  simp only [Coins.hear, update_apply]; split_ifs with w; exacts [w ▸ rfl, rfl]
theorem heard_spec (M : Coins p) (l e c) : (∀ z y, M.log z = some y → (heard M l e c).log z = some y) ∧
    (∀ z y, (heard M l e c).log z = some y → M.log z = some y ∨ ∃ i ∈ l.signers, z = (i, l.coin.1.salt i, l.coin.2, c i) ∧ y = e i) ∧
    ∀ i ∈ l.signers, (heard M l e c).log (i, l.coin.1.salt i, l.coin.2, c i) ≠ none := by
  unfold heard
  simp only [← mem_toList (s := l.signers)]
  induction l.signers.toList generalizing M with
  | nil => exact ⟨fun _ _ => id, fun _ _ => .inl, nofun⟩
  | cons i L ih =>
    obtain ⟨a, b, d⟩ := ih (M.hear i (l.coin.1.salt i) l.coin.2 (e i) (c i))
    refine ⟨fun z y u => a z y ?_, fun z y u => (b z y u).elim (fun u => ?_) fun ⟨k, m, u⟩ => .inr ⟨k, List.mem_cons_of_mem _ m, u⟩, fun k m => ?_⟩
    · rw [hear_log, u]; split_ifs <;> rfl
    · rw [hear_log] at u
      split_ifs at u with w; swap; · exact .inl u
      rcases o : M.log z with _ | y' <;> rw [o] at u
      exacts [.inr ⟨i, List.mem_cons_self, w, (Option.some.inj u).symm⟩, .inl u]
    · rcases List.mem_cons.1 m with rfl | m; swap; · exact d k m
      obtain ⟨y, u⟩ : ∃ y, (M.hear k (l.coin.1.salt k) l.coin.2 (e k) (c k)).log (k, l.coin.1.salt k, l.coin.2, c k) = some y := by
        rw [hear_log, if_pos rfl]; cases M.log _ <;> exact ⟨_, rfl⟩
      exact fun w => by cases w.symm.trans (a _ _ u)
/-- A post that reads no commitment and changes no note. -/
theorem Inv.quiet (h : Inv Cs B M T G) (a : Grows T T') (o : ∀ j n i e, T' (hc j n i e) = T (hc j n i e)) (e₁ : B'.left = B.left) (e₂ : B'.barred = B.barred)
    (e₃ : B'.settled = B.settled) : Inv Cs B' M T' G :=
  have := h.heard a rfl (fun _ _ => id) (fun _ _ _ _ _ => .inl) fun _ _ _ _ _ u => .inl (o .. ▸ u)
  ⟨e₁ ▸ this.set, e₁ ▸ this.left, this.logged, this.log, fun l b u => (this.barred l b (e₂ ▸ u)).next .rfl (fun _ => id) (e₁ ▸ fun _ _ => id), e₁ ▸ e₃ ▸ this.settled⟩
/-- The entry that List names without a preimage. -/
def aim (M : Coins p) (Cs : Finset p.Signer) : Post R → Aims p
  | .list _ l _ => (Option.map (fun i => (i, l.coin.1.salt i, l.coin.2, l.root i)) {i ∈ l.signers ∩ Cs | M.found l i = none}.min).toList
  | _ => []
theorem aim_fresh (h : Inv Cs B M T G) (x : Post R) (b : Bad T (aim M Cs x ++ G)) : Bad T G := b.imp id fun ⟨y, m, e, u⟩ => by
  refine (List.mem_append.1 m).elim (fun m => ?_) fun m => ⟨y, m, e, u⟩
  cases x <;> simp only [aim, List.not_mem_nil] at m
  obtain ⟨i, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m)
  exact (h.logged _ _ _ _ _ u (mem_filter.1 (mem_of_min a)).2).elim
theorem wp_test (M : Coins p) (j l own e) (T : Cells R) : Wp Table.law (onCells (M.test j l own e)) T fun r T' => ∃ c, r = (Gives j l own e c, heard M l e c) ∧
    ∀ i ∈ l.signers, Got M i (l.coin.1.salt i) l.coin.2 (e i) (c i) T' := by
  simp only [Coins.test, opening, onCells_map, onCells_each, onCells_ite]
  refine Wp.map ((Wp.each (Q := fun i c T' => i ∈ l.signers → Got M i (l.coin.1.salt i) l.coin.2 (e i) c T') (fun i T => ?_) (fun i c T T' q g m => ?_) T).mono
    fun c T' q => ⟨c, rfl, q⟩)
  · exact .ite (fun _ => (wp_read M _ _ _ _ T).mono fun _ _ u _ => u) fun n => .pure fun m => (n m).elim
  · exact (q m).imp id (.imp id (g _ _))
theorem Inv.test (h : Inv Cs B M T G) {j l own e ok c} (a : B.Allows C Cs (R := R) (.test j l own e ok)) (g : Grows T T')
    (o : ∀ z, ¬ Reads M (.test j l own e ok) z → T' z = T z) (got : ∀ i ∈ l.signers, Got M i (l.coin.1.salt i) l.coin.2 (e i) (c i) T') :
    (∀ r : Prop, (r → Gives j l own e c) → Inv Cs (B.after Cs (R := R) (.test j l own e ok) r) (Coins'.heard M l e c) T' G) ∧ (Gives j l own e c → ¬ ok → Bad T' G) := by
  obtain ⟨s₁, s₂, s₃⟩ := heard_spec M l e c
  have k : Inv Cs B (Coins'.heard M l e c) T' G := by
    refine h.heard g (heard_set ..) s₁ (fun j n i c e u => (s₂ _ _ u).imp id ?_) fun j' n i e' c' u => ?_
    · rintro ⟨i, m, ⟨⟩, rfl⟩; exact got _ m
    · by_cases w : Reads (R := R) M (.test j l own e ok) (hc j' n i e')
      · obtain ⟨i, m, w, ⟨⟩⟩ := w
        rcases got _ m with d | d
        · cases w.symm.trans d
        · cases d.2.symm.trans u; exact .inr (s₃ _ m)
      · exact .inl (o _ w ▸ u)
  have root (p : Gives j l own e c) (i) (m : i ∈ l.signers) : c i = l.root i := by simpa [m] using p.2 i
  have free (i) (n : ∀ l', B.left (trio l i) ≠ some (l', e i)) (p : Gives j l own e c) (m : i ∈ l.signers) : T' (hashOf l i (e i)) = some (l.root i) :=
    root p i m ▸ ((got i m).resolve_left fun d => let ⟨l', w⟩ := (h.set _ _ _ _ _ d).1; n l' w).2
  have corrupt (i) (m : i ∈ l.signers ∩ Cs) (l') : B.left (trio l i) ≠ some (l', e i) := fun w => (mem_sdiff.1 (h.left _ _ _ _ _ w).2.1).2 (mem_inter.1 m).2
  refine ⟨fun r pr => ?_, fun p n => ?_⟩
  · simp only [Rec.after]
    split_ifs with hr; swap; · exact k
    refine ⟨k.set, k.left, k.logged, k.log, fun l' b u => ?_, k.settled⟩
    simp only [update_apply] at u
    split_ifs at u with w; swap; · exact k.barred l' b u
    subst w
    rcases d : B.barred l' with _ | b' <;> rw [d] at u
    swap; · cases u; exact k.barred _ _ d
    have m := mem_filter.1 (mem_of_min u)
    rcases q : B.left (trio l' b) with _ | ⟨l'', e'⟩
    · exact .inr (.inr (.inr ⟨_, free b (by simp [q]) (pr hr) (mem_sdiff.1 m.1).1⟩))
    · exact .inr (.inr (.inl ⟨l'', e', q, fun w => by simpa [Rec.seedOn, q, w] using m.2⟩))
  have own' := seedOn_left a.1
  have mj := h.left _ _ _ _ _ own'
  have sj : T' (sealOf l j) = some (l.root j) := by
    rcases got j (mem_sdiff.1 mj.2.1).1 with d | d
    · exact root p j (mem_sdiff.1 mj.2.1).1 ▸ g _ _ (h.set _ _ _ _ _ d).2
    · exact (mj.1 (p.1 ▸ d.1)).elim
  rcases a.2 n with b | ⟨e', b, ne⟩
  · rcases k.barred l j b with ⟨c, u, w⟩ | ⟨i, m, u⟩ | ⟨l', y, u, w⟩ | ⟨y, u⟩
    · exact (w (Option.some.inj (u.symm.trans sj))).elim
    · exact .inr ⟨_, u, _, free i (corrupt i m) p (mem_inter.1 m).1⟩
    · cases u.symm.trans own'; exact (w rfl).elim
    · exact .inl ⟨.hash .., .seal .., _, nofun, u, sj⟩
  · obtain ⟨i, ne⟩ := ne_iff.1 ne
    obtain ⟨q₁, q₂, q₃⟩ := k.settled l e' b i
    by_cases m : i ∈ l.signers; swap
    · exact (ne ((q₁ m).trans (by simpa [m] using p.2 i : e i = 0).symm)).elim
    by_cases m' : i ∈ Cs
    · exact .inl ⟨.hash .., .hash .., _, fun w => ne (by injection w), q₃ (mem_inter.2 ⟨m, m'⟩), free i (corrupt i (mem_inter.2 ⟨m, m'⟩)) p m⟩
    · obtain ⟨u, w⟩ := q₂ (mem_sdiff.2 ⟨m, m'⟩)
      exact .inl ⟨.hash .., .seal .., _, nofun, free i (fun l' d => ne (congrArg Prod.snd (Option.some.inj (u.symm.trans d)))) p m, w⟩
theorem wp_list (cut) (M : Coins p) (j l last) (T : Cells R) : Wp Table.law (mid C Cs cut (.list j l last) M) T fun r T' => ∃ s,
    (last → ∃ c, r.1.1 = barOf Cs M l j c ∧ ∀ i ∈ l.signers \ Cs, T' (sealOf l i) = some (c i)) ∧ (¬ last → r.1.1 = none) ∧ (r.1.2.1 = fun i => (M.found l i).getD 0) ∧
    T' (sealOf l j) = some s ∧ r.2 = { M with set := update M.set (j, l.coin.1.salt j, l.coin.2, r.1.2.2) (some s) } := by
  have tail (b : Option p.Signer) (T : Cells R) : Wp Table.law (onCells do
      let e : Word ← look (.seed j (l.coin.1.salt j) l.coin.2)
      (fun S => ((b, fun i => (M.found l i).getD 0, e), S)) <$> M.tie j (l.coin.1.salt j) l.coin.2 e) T fun r T' => ∃ s, r.1.1 = b ∧
      (r.1.2.1 = fun i => (M.found l i).getD 0) ∧ T' (sealOf l j) = some s ∧ r.2 = { M with set := update M.set (j, l.coin.1.salt j, l.coin.2, r.1.2.2) (some s) } := by
    simp only [Coins.tie, onCells_bind, onCells_map]
    exact Wp.bind fun r _ => Wp.map (Wp.map ((Wp.call (sealOf l j) _).mono fun s _ u => ⟨s, rfl, rfl, u, rfl⟩))
  simp only [mid, onCells_ite]
  refine .ite (fun h => ?_) fun h => (tail none T).mono fun r T' ⟨s, a, b⟩ => ⟨s, fun w => (h w).elim, fun _ => a, b⟩
  rw [onCells_bind]
  simp only [Coins.barred, onCells_bind (each _ _), onCells_each, onCells_ite, onCells_pure]
  refine Wp.bind (Wp.bind ((Wp.each (Q := fun i c T' => i ∈ l.signers \ Cs → T' (sealOf l i) = some c) (fun i T => ?_) (fun i c T T' q g m => g _ _ (q m)) T).mono
    fun c T₁ q => Wp.pure (((tail _ T₁).and (wp_grows _ _)).mono fun r T' ⟨⟨s, a, b⟩, g⟩ => ⟨s, fun _ => ⟨c, a, fun i m => g _ _ (q i m)⟩, fun w => (w h).elim, b⟩)))
  exact .ite (fun _ => (Wp.call (sealOf l i) T).mono fun _ _ u _ => u) fun n => .pure fun m => (n m).elim
theorem Inv.list (h : Inv Cs B M T G) {cut j l last} (a : B.Allows C Cs (R := R) (.list j l last)) :
    Wp Table.law (mid C Cs cut (.list j l last) M) T fun r T' => Inv Cs (B.after Cs (R := R) (.list j l last) r.1) r.2 T' (aim (R := R) M Cs (.list j l last) ++ G) := by
  refine (((only_mid cut _ M).wp T).and (wp_list cut M j l last T)).mono fun ⟨⟨b, named, e⟩, M'⟩ T' ⟨⟨g, o⟩, s, w₁, w₂, w₃, w₄, w₅⟩ => ?_
  dsimp only at w₁ w₂ w₃ w₅; subst w₃ w₅
  have k : Inv Cs B M T' G := h.quiet g (fun _ _ _ _ => o _ (by simp [Reads])) rfl rfl rfl
  have keep (t y) (u : B.left t = some y) : update B.left (trio l j) (some (l, e)) t = some y := by
    rw [update_of_ne fun w => by rw [w, a.2.2.2.1] at u; cases u]; exact u
  refine ⟨fun j' n i e' c u => ?_, fun j' n i l' e' u => ?_, k.logged, k.log, fun l' b' u => ?_, fun l' e' u => ?_⟩
  · simp only [update_apply] at u
    split_ifs at u with d
    · cases d; cases u; exact ⟨⟨l, update_self ..⟩, w₄⟩
    · exact (k.set _ _ _ _ _ u).imp (fun ⟨l', q⟩ => ⟨l', keep _ _ q⟩) id
  · simp only [Rec.after, update_apply] at u ⊢
    split_ifs at u with d
    · cases d; cases u; exact ⟨by simp, a.1, a.2.1⟩
    · refine (k.left _ _ _ _ _ u).imp (fun q => ?_) id
      split_ifs; exacts [nofun, q]
  · simp only [Rec.after, update_apply] at u
    have old (u : B.barred l' = some b') := (k.barred l' b' u).next (B' := B.after Cs (R := R) (.list j l last) (b, fun i => (M.found l i).getD 0, e)) .rfl
      (List.subset_append_right (aim (R := R) M Cs (.list j l last)) _) keep
    split_ifs at u with d; swap; · exact old u
    subst d
    rcases q : B.barred l' with _ | b'' <;> rw [q] at u
    swap; · exact old (q.trans u)
    have hl : last := by_contra fun n => by rw [w₂ n] at u; cases u
    obtain ⟨c, rfl, hc'⟩ := w₁ hl
    rcases z : ({i ∈ l'.signers \ Cs | c i ≠ l'.root i}.min : Option p.Signer) with _ | y
    · simp only [barOf, z, Option.none_or] at u
      split_ifs at u with v
      obtain ⟨i, m, v⟩ := v
      obtain ⟨i', m'⟩ := min_of_mem (mem_filter.2 ⟨m, v⟩ : i ∈ {i ∈ l'.signers ∩ Cs | M.found l' i = none})
      exact .inr (.inl ⟨i', (mem_filter.1 (mem_of_min m')).1, List.mem_append_left _ (by simp only [aim, m']; exact List.mem_singleton_self _)⟩)
    · simp only [barOf, z, Option.none_or, Option.some_or] at u
      cases u
      have m := mem_filter.1 (mem_of_min z)
      exact .inl ⟨_, hc' _ m.1, m.2⟩
  · have old (u : B.settled l' = some e') (i) := (k.settled l' e' u i).imp id (And.imp (fun w m => (w m).imp (keep _ _) id) id)
    simp only [Rec.after] at u
    split_ifs at u with d; swap; · exact old u
    simp only [update_apply] at u
    split_ifs at u with d'; swap; · exact old u
    subst d'; cases u
    obtain ⟨c, rfl, hc'⟩ := w₁ d.1
    have z := (Option.or_eq_none_iff.1 d.2).2
    obtain ⟨z₁, z₂⟩ := Option.or_eq_none_iff.1 z
    have true' (i) (m : i ∈ l'.signers \ Cs) : c i = l'.root i := by_contra fun n => by
      simpa [min_eq_top.1 z₁] using (mem_filter.2 ⟨m, n⟩ : i ∈ {i ∈ l'.signers \ Cs | c i ≠ l'.root i})
    intro i
    refine ⟨fun m => ?_, fun m => ⟨?_, true' i m ▸ hc' i m⟩, fun m => ?_⟩
    · rw [update_of_ne fun w : i = j => m (w ▸ (mem_sdiff.1 a.1).1), if_neg fun w => m (mem_inter.1 w).1]
      rcases q : B.seedOn l' i with _ | y; · rfl
      exact (m (mem_sdiff.1 (k.left _ _ _ _ _ (seedOn_left q)).2.1).1).elim
    · by_cases q : i = j
      · subst q; simp [Rec.after]
      · obtain ⟨y, v⟩ := Option.ne_none_iff_exists'.1 (a.2.2.2.2.1 d.1 i (mem_erase.2 ⟨q, m⟩))
        rw [update_of_ne q, if_neg fun w => (mem_sdiff.1 m).2 (mem_inter.1 w).2, v]
        exact keep _ _ (seedOn_left v)
    · rw [update_of_ne fun w : i = j => (mem_sdiff.1 a.1).2 (w ▸ (mem_inter.1 m).2), if_pos m]
      rcases q : M.found l' i with _ | y
      · rw [if_pos ⟨i, m, q⟩] at z₂; cases z₂
      · exact k.log _ _ _ _ _ q (mem_inter.1 m).2
/-- All posts but the test of seeds. -/
theorem Inv.next (h : Inv Cs B M T G) {cut} {x : Post R} (a : B.Allows C Cs x) (n : ∀ j l own e ok, x ≠ .test j l own e ok) :
    Wp Table.law (mid C Cs cut x M) T fun r T' => Inv Cs (B.after Cs x r.1) r.2 T' (aim M Cs x ++ G) := by
  have o := (only_mid (C := C) (Cs := Cs) cut x M).wp (ν := Table.law) T
  cases x with
  | list => exact h.list a
  | test => exact (n _ _ _ _ _ rfl).elim
  | hash j k i e =>
    have q : Wp Table.law (mid C Cs cut (.hash j k i e) M) T fun r T' => Got M j k i e r.1 T' ∧ r.2 = M.hear j k i e r.1 := by
      simp only [mid, lean, onCells_map]; exact Wp.map ((wp_read M j k i e T).mono fun _ _ u => ⟨u, rfl⟩)
    refine (o.and q).mono fun ⟨c, M'⟩ T' ⟨⟨g, o⟩, u, w⟩ => ?_
    dsimp only at u w ⊢; subst w
    refine h.heard g rfl (fun z y d => by rw [hear_log, d]; split_ifs <;> rfl) (fun j' n' i' c' e' d => ?_) fun j' n' i' e' c' d => ?_
    · rw [hear_log] at d
      split_ifs at d with w; swap; · exact .inl d
      cases w
      rcases q : M.log (j, k, i, c) with _ | y <;> rw [q] at d
      exacts [by cases d; exact .inr u, .inl d]
    · by_cases w : Reads (R := R) M (.hash j k i e) (hc j' n' i' e')
      · obtain ⟨w, ⟨⟩⟩ := w
        rcases u with u | u
        · cases w.symm.trans u
        · cases u.2.symm.trans d; right; rw [hear_log, if_pos rfl]; cases M.log _ <;> nofun
      · exact .inl (o _ w ▸ d)
  | other z =>
    exact (o.and (Wp.map (f := fun c => (c, M)) (Ψ := fun r _ => r.2 = M) fun _ _ => rfl)).mono fun r T' ⟨⟨g, o⟩, w⟩ =>
      w ▸ h.quiet g (fun _ _ _ _ => o _ fun d => a (by cases d; trivial)) rfl rfl rfl
  | draw | macs | take =>
    refine (o.and (Φ' := fun r _ => r.2 = M) ?_).mono fun r T' ⟨⟨g, o⟩, w⟩ => ?_
    · simp only [mid, lean, onCells_map]; exact Wp.map fun _ _ => rfl
    · rw [w]; exact h.quiet g (fun _ _ _ _ => o _ (by simp [Reads])) rfl rfl rfl

end LargeFew.Wire.Coins'
