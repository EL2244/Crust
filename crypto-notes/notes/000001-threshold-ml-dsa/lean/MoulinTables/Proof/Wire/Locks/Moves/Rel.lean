import MoulinTables.Proof.Wire.Locks.Moves.Early

/-! # The relation between the board with pads gone and the board between, and the calls that send no message -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (coupled_seq coupled_maps coupled_binds)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

/-- The spots at which the two tables differ. -/
def Special (B : Board R) : Spot p → Prop
  | .body v i g => Apart C' v.list.signers g ∧ g ∈ B.who (.step v) ∧ Released v i
  | .lock v i j => j ∉ C' ∧ j ∈ B.who (.step v) ∧ Released v i
/-- The owner has sent on the view of the spot, or the keys of the spot are open. -/
def Reached (B : Board R) (U : Set (Key p)) : Spot p → Prop
  | .body v i j => j ∈ B.who (.step v) ∨ chainKeys v i j ⊆ U
  | .lock v i j => j ∈ B.who (.step v) ∨ .acc (position v i).kit j ∈ U
/-- The value `y` is the answer at the true and open point `z`. -/
def Good (U : Set (Key p)) (K : Cells R) (z : Hash R) (y : z.Val) : Prop := owner z ∉ C' ∧ Shaped z ∧ (∀ g ∈ guesses z, g.1 ∈ U) ∧
  TrueAt K (guesses z) ∧ ∃ x, K (.spot (spotOf z)) = some x ∧ uncast z x = y
def bodyOf (m : Terms R) : Inner R := m.2.2.2
structure Tied (B B' : Board R) (U : Set (Key p)) (K K' : Cells R) (I : View p → Option (Inner R)) : Prop where
  inv : Inv C B U
  (who : B'.who = B.who) (jobs : B'.jobs = B.jobs) (bases : B'.bases = B.bases) (last : B'.last = B.last) (masked : B'.masked = B.masked)
  unset : ∀ z, B.set z = none
  plain : ∀ c, c.Plain → K c = K' c
  spots : ∀ y, ¬ Special C' B y → K (.spot y) = K' (.spot y)
  reached : ∀ y, K (.spot y) ≠ none → Reached B U y
  sent : ∀ l j, (∀ v, l = .step v → ¬ Apart C' v.list.signers j) → B'.sent l j = B.sent l j
  clear : ∀ v j, ∃ x, B'.sent (.step v) j = ((B.sent (.step v) j).1, (B.sent (.step v) j).2.1, (B.sent (.step v) j).2.2.1, x)
  locks : ∀ v (i : Fin 16) j J, Special C' B (.lock v i j) → B.jobs (.step v) = some J →
    K (.spot (.lock v i j)) = some (B'.points (.step v) j i - J.setting.response C' v J.values i j)
  bodies : ∀ v (i : Fin 16) g, Special C' B (.body v i g) → ∃ b b', K (.spot (.body v i g)) = some b ∧ K' (.spot (.body v i g)) = some b' ∧ b'.2 = b.2 ∧
    ∀ k, b.1 k = if k ∈ v.list.signers then bodyOf (B'.sent (.step v) g) i k - bodyOf (B.sent (.step v) g) i k else b'.1 k
  inner : ∀ v g, Apart C' v.list.signers g → (g ∉ B.who (.step v) → I v = none) ∧ (g ∈ B.who (.step v) → ¬ v.list.signers \ C ⊆ B.who (.step v) →
    ∃ ι, I v = some ι ∧ ∀ (i : Fin 16) k, Released v i → k ∈ v.list.signers → bodyOf (B.sent (.step v) g) i k = ι i k)
  good : ∀ z y, B'.set z = some y → Good C' U K z y
  done : ∀ v J (i : Fin 16), Complete C B v J → Released v i → J.Live v i → ∃ s, Has K v s ∧
    (∀ g, Apart C' v.list.signers g → B'.set ((Spot.body v i g).point s) ≠ none) ∧
    (J.Passes v i → (v.list, i.val) ∈ B'.passed ∧ ∀ j ∈ v.list.signers \ C', B'.set ((Spot.lock v i j).point s) ≠ none)
/-- The relation on whole states. -/
def Paired (s : Board R × St R) (t : (Board R × St R) × (View p → Option (Inner R))) : Prop :=
  s.2.1 = t.1.2.1 ∧ Tied C C' s.1 t.1.1 s.2.1.opened s.2.2 t.1.2.2 t.2

variable {C C'} {B B' : Board R} {U : Set (Key p)} {K K' K₁ K₁' : Cells R} {I : View p → Option (Inner R)} {S : Side R}
theorem Good.mono {U'} {z : Hash R} {y} (h : Good C' U K z y) (u : U ⊆ U') (g : Widens K K₁) : Good C' U' K₁ z y :=
  ⟨h.1, h.2.1, fun x hx => u (h.2.2.1 x hx), fun x hx => g _ _ (h.2.2.2.1 x hx), let ⟨x, a, b⟩ := h.2.2.2.2; ⟨x, g _ _ a, b⟩⟩
theorem Tied.grow (h : Tied C C' B B' U K K' I) (pl : ∀ c, c.Plain → K₁ c = K₁' c) (g : Widens K K₁) (g' : Widens K' K₁')
    (sp : ∀ y, (K₁ (.spot y) = K (.spot y) ∧ K₁' (.spot y) = K' (.spot y)) ∨ (K₁ (.spot y) = K₁' (.spot y) ∧ Reached B U y)) :
    Tied C C' B B' U K₁ K₁' I :=
  { h with
    plain := pl
    spots := fun y n => (sp y).elim (fun e => e.1.trans ((h.spots y n).trans e.2.symm)) (·.1)
    reached := fun y n => (sp y).elim (fun e => h.reached y (e.1 ▸ n)) (·.2)
    locks := fun v i j J a b => g _ _ (h.locks v i j J a b)
    bodies := fun v i j a => let ⟨b, b', x, y, z⟩ := h.bodies v i j a; ⟨b, b', g _ _ x, g' _ _ y, z⟩
    good := fun z y e => (h.good z y e).mono subset_rfl g
    done := fun v J i a b c => let ⟨s, x, y⟩ := h.done v J i a b c; ⟨s, x.mono fun c _ => g c, y⟩ }
theorem Tied.allows (h : Tied C C' B B' U K K' I) (x : Post R) : B'.Allows C x ↔ B.Allows C x := by
  cases x <;> simp only [Board.Allows, h.who, h.jobs, h.bases, h.last, h.masked]

/-! ## True points -/
theorem point_true {y : Spot p} {s : Secrets R} (h : Has K y.view s) :
    Shaped (y.point s) ∧ TrueAt K (guesses (y.point s)) ∧ spotOf (y.point s) = y := by
  cases y with
  | lock v i j => exact ⟨trivial, fun g hg => by obtain rfl := List.mem_singleton.1 hg; exact (h.2 i j).2.1, rfl⟩
  | body v i j =>
    refine ⟨⟨by simp only [chainOf]; split_ifs <;> simp, by simp [chainOf]⟩, fun g hg => ?_, rfl⟩
    simp only [Spot.point, guesses, chainOf, List.mem_cons, List.mem_append, List.mem_map] at hg
    rcases hg with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact (h.1 j).1
    · split_ifs at hx
      · rw [List.zip_map_right, List.mem_map] at hx
        obtain ⟨⟨a, b⟩, e, rfl⟩ := hx
        obtain rfl : a = b := by
          rw [List.zip_eq_zipWith, List.zipWith_self] at e
          obtain ⟨_, -, e⟩ := List.mem_map.1 e
          cases e; rfl
        exact (h.2 _ j).2.2.1
      · simp at hx
    · rw [List.zip_map_right, List.mem_map] at hx
      obtain ⟨⟨a, b⟩, e, rfl⟩ := hx
      obtain rfl : a = b := by
          rw [List.zip_eq_zipWith, List.zipWith_self] at e
          obtain ⟨_, -, e⟩ := List.mem_map.1 e
          cases e; rfl
      exact (h.2 _ j).1
theorem eq_map_of_zip {α β : Type} {l : List α} {k : List β} {f : α → β} (e : k.length = l.length) (h : ∀ x ∈ l.zip k, x.2 = f x.1) : k = l.map f := by
  induction l generalizing k with
  | nil => exact List.length_eq_zero_iff.1 e
  | cons a l ih =>
    cases k with
    | nil => cases e
    | cons b k => exact congrArg₂ _ (h (a, b) (by simp)) (ih (by simpa using e) fun x hx => h x (by simp [hx]))
theorem point_unique {z : Hash R} {s : Secrets R} (h : Has K (spotOf z).view s) (a : Shaped z) (t : TrueAt K (guesses z)) :
    z = (spotOf z).point s := by
  cases z with
  | lock v i j k => exact congrArg _ (Option.some.inj ((t _ (List.mem_singleton.2 rfl)).symm.trans (h.2 i j).2.1))
  | body v i j k =>
    refine congrArg _ (Prod.ext (Option.some.inj ((t _ List.mem_cons_self).symm.trans (h.1 j).1)) (Prod.ext ?_ ?_))
    · have := a.1
      simp only [chainOf]
      split_ifs at this ⊢
      · exact eq_map_of_zip this fun x hx => Option.some.inj ((t ⟨.guard (kitOf v x.1) j, x.2⟩
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hx)))).symm.trans (h.2 _ j).2.2.1)
      · exact List.length_eq_zero_iff.1 this
    · exact eq_map_of_zip (by simpa using a.2) fun x hx => Option.some.inj ((t ⟨.rej (kitOf v x.1) j, x.2⟩
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hx)))).symm.trans (h.2 _ j).1)
theorem chain_own {σ : Setting R} {v s i j} (h : j ∉ C') : σ.chain C' v s i j = chainOf s v i j := by
  simp only [Setting.chain, chainOf, firsts, Named.gateKey, Named.guardKey, Named.seeds, if_neg h]
theorem reached_of_open {z : Hash R} (a : Shaped z) (o : ∀ g ∈ guesses z, g.1 ∈ U) : Reached B U (spotOf z) := by
  cases z with
  | lock v i j k => exact .inr (o _ (List.mem_singleton.2 rfl))
  | body v i j k => exact .inr fun c hc => let ⟨x, hx, e⟩ := (guesses_keys a c).2 hc; e ▸ o x hx
/-- A true and open point at a spot where the tables differ was set. -/
theorem Tied.set_of_special (h : Tied C C' B B' U K K' I) {z : Hash R} (a : Shaped z) (o : ∀ g ∈ guesses z, g.1 ∈ U)
    (g : Widens K K₁) (t : TrueAt K₁ (guesses z)) (s : Special C' B (spotOf z)) : B'.set z ≠ none := by
  cases z with
  | lock v i j k =>
    obtain ⟨J, at', -⟩ := h.inv.at s.2.1
    obtain ⟨c, l, ps⟩ := h.inv.of_acc at' s.2.2 (o _ (List.mem_singleton.2 rfl))
    obtain ⟨x, hx, -, e⟩ := h.done v J i c s.2.2 l
    rw [point_unique (hx.mono fun c _ => g c) a t]
    exact (e ps).2 j (mem_sdiff.2 ⟨(mem_sdiff.1 (at'.facts h.inv).2.1).1, s.1⟩)
  | body v i j k =>
    obtain ⟨J, at', -⟩ := h.inv.at s.2.1
    obtain ⟨c, l⟩ := h.inv.of_chain at' (mem_sdiff.1 s.1.1).1 s.2.2 fun c hc => let ⟨x, hx, e⟩ := (guesses_keys a c).2 hc; e ▸ o x hx
    obtain ⟨x, hx, e, -⟩ := h.done v J i c s.2.2 l
    rw [point_unique (hx.mono fun c _ => g c) a t]
    exact e j s.1

/-! ## The operations on cells, one by one -/
theorem host_eq (x : Op R) : host C' x (S, K) = (rd (onCells C' false x S) K).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem rd_apart (z : Hash R) : rd (apartCall z S) K = (ro hashLaw z S.T).map fun r => ((r.1, { S with T := r.2 }), K) := by
  simp only [rd, apartCall, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem host_apart {z : Hash R} (h : owner z ∈ C') : host C' (.hash z) (S, K) = (ro hashLaw z S.T).map fun r => (r.1, { S with T := r.2 }, K) := by
  rw [host_eq, onCells, if_pos (.inl h), rd_apart, PMF.map_comp]; rfl
theorem host_own (y : Spot p) : host C' (.own y) (S, K) = (ro (Cell.law R) (.spot y) K).map fun r => (r.1, S, r.2) := by
  simp only [host_eq, onCells, Bool.false_eq_true, if_false, rd, lawWith_map, PMF.map_comp, pure_bind]
  erw [lawWith_call]; rfl
theorem host_secrets (v : View p) : host C' (.secrets v) (S, K) = (rd (secretCells v) K).map fun r => (r.1, S, r.2) := by
  simp only [host_eq, onCells, rd, lawWith_map, PMF.map_comp]; rfl
theorem host_open (v : View p) (W) : host C' (.open v W) (S, K) = .pure ((), { S with opened := S.opened ∪ {c ∈ W | c.In v} }, K) := by
  simp only [host_eq, onCells, Bool.false_eq_true, if_false, rd, pure_bind, lawWith_pure, PMF.pure_map]
theorem host_good {z : Hash R} {y} (h : Good C' S.opened K z y) : host C' (.hash z) (S, K) = .pure (y, S, K) := by
  obtain ⟨a, b, c, d, x, e, rfl⟩ := h
  have f : (guesses z).find? (fun g => decide (g.1 ∉ S.opened)) = none := List.find?_eq_none.2 fun g hg => by simpa using c g hg
  have t := allTrue_pure d; have r := rd_some e
  simp only [rd] at t r
  simp only [host_eq, onCells, if_neg (not_or.2 ⟨a, not_not.2 b⟩), f, rd, lawWith_seq, t, PMF.pure_bind, if_true, lawWith_map, r, PMF.pure_map]
/-- A call of `Hash` at a point that was not set. -/
theorem Tied.hash (h : Tied C C' B B' S.opened K K' I) {z : Hash R} (e : B'.set z = none) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2.1 = r'.2.1 ∧ Tied C C' B B' r.2.1.opened r.2.2 r'.2.2 I) 1 0
      (host C' (.hash z) (S, K)) (host C' (.hash z) (S, K')) := by
  have apart {S' : Side R} {K₁ K₁'} (o : S'.opened = S.opened) (h : Tied C C' B B' S.opened K₁ K₁' I) :
      Coupled (fun (r r' : (z.Val × Side R) × Cells R) => r.1 = r'.1 ∧ Tied C C' B B' r.1.2.opened r.2 r'.2 I) 1 0
        (rd (apartCall z S') K₁) (rd (apartCall z S') K₁') := by
    rw [rd_apart, rd_apart]; exact coupled_maps _ fun _ _ => ⟨rfl, o ▸ h⟩
  rw [host_eq, host_eq]
  refine Coupled.map (Coupled.mono (Rel := fun r r' => r.1 = r'.1 ∧ Tied C C' B B' r.1.2.opened r.2 r'.2 I) ?_
    (fun r r' c => ⟨congrArg (·.1) c.1, congrArg (·.2) c.1, c.2⟩) le_rfl le_rfl)
  simp only [onCells]
  split_ifs with c
  · exact apart rfl h
  split
  · exact apart rfl h
  rename_i f
  have o : ∀ g ∈ guesses z, g.1 ∈ S.opened := fun g hg => by simpa using List.find?_eq_none.1 f g hg
  have sh := not_not.1 (not_or.1 c).2
  unfold rd
  rw [lawWith_seq, lawWith_seq]
  refine coupled_seq (reads_agree (reads_every _) h.plain) ?_
  rintro ⟨t, K₁⟩ ⟨_, K₁'⟩ ⟨rfl, pl, off, m, m'⟩
  have h₁ := h.grow pl (grows _ _ _ m) (grows _ _ _ m') fun y => .inl (off _ id)
  dsimp only
  split_ifs with ht
  swap; · exact apart rfl h₁
  have ns : ¬ Special C' B (spotOf z) := fun s => h.set_of_special sh o (grows _ _ _ m) (allTrue_mem _ _ _ m ht) s e
  rw [lawWith_map, lawWith_map]
  refine Coupled.map ((reads_agree (B := fun c => c.Plain ∨ c = .spot (spotOf z)) (p := cell (.spot (spotOf z))) ⟨.inr rfl, fun _ => trivial⟩
    fun c hc => hc.elim (pl c) (· ▸ h₁.spots _ ns)).mono (fun r r' ⟨e, a, b, m, m'⟩ => ⟨by rw [e], ?_⟩) le_rfl le_rfl)
  refine h₁.grow (fun c hc => a c (.inl hc)) (grows _ _ r m) (grows _ _ r' m') fun y => ?_
  by_cases n : y = spotOf z
  · exact .inr ⟨a _ (.inr (n ▸ rfl)), n ▸ reached_of_open sh o⟩
  · exact .inl (b _ fun c => c.elim id fun c => n (Cell.spot.inj c))

end MoulinTables.Wire.Locks
