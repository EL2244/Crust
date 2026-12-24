import Common.Channels.Proof.SoundBase
/-! # What tags and calls of the hash do to the simulator's tables -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {bad : τ.Id → Prop}

theorem likely_elim {Y : Type} [Fintype Y] [Nonempty Y] (o : Option Y) {P : Y → Prop} {ε : ℝ≥0∞}
    (h : ∀ y, o = some y → P y) (h' : o = none → Likely (unif Y) P ε) : Likely (o.elim (unif Y) .pure) P ε := by
  cases o with
  | none => exact h' rfl
  | some y => exact (Likely.pure (h y rfl)).mono (fun _ => id) zero_le
/-- Streams read for the peers of a list add entries for honest peers alone. -/
def Added (bad : τ.Id → Prop) (i : τ.Id) (l : List τ.Id) (x : τ.Id → Γ.Input) (T T' : Table Γ) : Prop :=
  ∀ k, (T' k).isSome → (T k).isSome ∨ ∃ j ∈ l, ¬ bad j ∧ k = (Γ.handle i j (x j), x j)
variable {i : τ.Id} (hi : ¬ bad i)
include hi in
theorem streams_add {β : Type} (f : τ.Id → Γ.Stream → β) (x : τ.Id → Γ.Input) : ∀ (l : List τ.Id) (z : Γ.Net × Table Γ),
    Likely (lawWith (onTables bad (some i)) (l.mapM fun j => f j <$> stream j (x j)) z)
      (fun r => r.2.1 = z.1 ∧ Added bad i l x z.2 r.2.2) 0
  | [], z => .pure ⟨rfl, fun _ h => .inl h⟩
  | j :: l, z => by
    rw [List.mapM_cons, lawWith_seq, lawWith_map]
    erw [lawWith_call, tables_stream hi]
    refine Likely.bind0 (P := fun r => r.2.1 = z.1 ∧ Added bad i [j] x z.2 r.2.2) (.map ?_) fun r hr => ?_
    · split_ifs with c
      · exact .pure ⟨rfl, fun _ h => .inl h⟩
      · refine .map (.sure fun y => ⟨rfl, fun k h => ?_⟩)
        by_cases e : k = (Γ.handle i j (x j), x j)
        · exact .inr ⟨j, by simp, c, e⟩
        · exact .inl (by simpa [update_of_ne e] using h)
    · rw [lawWith_seq]
      refine (streams_add f x l r.2).bind0 fun r' hr' => .pure ⟨hr'.1.trans hr.1, fun k h => ?_⟩
      rcases hr'.2 k h with h | ⟨j', hj, h⟩
      · exact (hr.2 k h).imp id fun ⟨j', hj, h⟩ => ⟨j', by simp_all, h⟩
      · exact .inr ⟨j', List.mem_cons_of_mem _ hj, h⟩
theorem unif_tag : (unif Γ.Stream).map (·.2.2) = unif Γ.Tag := ext_mean fun g => by
  rw [mean_map, mean_unif_prod]
  simp only [mean_unif_prod (α := ρ.D) fun y => g y.2, mean_const]
include hi in
/-- Right tags from honest senders were in the table before, but for a guess. -/
theorem streams_match (x : τ.Id → Γ.Input) (hx : ∀ j, (x j).2.1 = j) (tags : τ.Id → Γ.Tag) : ∀ (l : List τ.Id) (_ : l.Nodup)
    (z : Γ.Net × Table Γ), Likely (lawWith (onTables bad (some i)) (l.mapM fun j => (·.2.2) <$> stream j (x j)) z)
      (fun r => r.1 = l.map tags → ∀ j ∈ l, ¬ bad j → (z.2 (Γ.handle i j (x j), x j)).isSome)
      (l.length * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹)
  | [], _, z => (Likely.sure fun _ _ _ h => nomatch h).mono (fun _ => id) zero_le
  | j :: l, hl, z => by
    rw [List.mapM_cons, lawWith_seq, lawWith_map, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    erw [lawWith_call, tables_stream hi]
    refine Likely.bind (P := fun r => (r.1 = tags j → ¬ bad j → (z.2 (Γ.handle i j (x j), x j)).isSome) ∧
      ∀ k ∈ l, r.2.2 (Γ.handle i k (x k), x k) = z.2 (Γ.handle i k (x k), x k)) (.map ?_) fun r hr => ?_
    · split_ifs with c
      · exact (Likely.pure ⟨fun _ h => absurd c h, fun _ _ => rfl⟩).mono (fun _ => id) zero_le
      · have ne (y) (k) (hk : k ∈ l) : update z.2 (Γ.handle i j (x j), x j) (some y) (Γ.handle i k (x k), x k) =
            z.2 (Γ.handle i k (x k), x k) := update_of_ne (fun e => (List.nodup_cons.1 hl).1 (by
          rw [← hx j, ← show x k = x j from congrArg Prod.snd e, hx]; exact hk)) ..
        refine .map (likely_elim _ (fun y e => ⟨fun _ _ => by rw [e]; rfl, ne y⟩) fun _ => ?_)
        exact (Likely.avoid _ unif_tag {tags j} (card_singleton _).le).mono
          (fun y h => ⟨fun e => absurd (mem_singleton.2 e) h, ne y⟩) (by simp)
    · rw [lawWith_seq, ← add_zero (_ * _)]
      refine (streams_match x hx tags l (List.nodup_cons.1 hl).2 r.2).bind fun r' hr' => .pure fun e k hk b => ?_
      obtain ⟨e1, e2⟩ := List.cons.inj e
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hr.1 e1 b
      · rw [← hr.2 k hk]; exact hr' e2 k hk b

abbrev GTable (Γ : Suite ρ) := ρ.Cx × τ.Id × Γ.Rnd → Option (Γ.Fp × Γ.W)
/-- The fingerprints at corrupt parties lie in `S`, and each belongs to one value. -/
def Apart (bad : τ.Id → Prop) (S : Finset Γ.Fp) (G : GTable Γ) : Prop := ∀ c j r y, bad j → G (c, j, r) = some y →
  y.1 ∈ S ∧ ∀ r' y', G (c, j, r') = some y' → y'.1 = y.1 → y' = y
/-- The table has grown by `k` entries at most, whose fingerprints are new. -/
structure Grown (bad : τ.Id → Prop) (S : Finset Γ.Fp) (G : GTable Γ) (S' : Finset Γ.Fp) (G' : GTable Γ) (k : ℕ) : Prop where
  sub : S ⊆ S'
  card : #S' ≤ #S + k
  keep : ∀ x y, G x = some y → G' x = some y
  fresh : ∀ x y, G x = none → G' x = some y → y.1 ∉ S
  apart : Apart bad S' G'
theorem Grown.refl {S} {G : GTable Γ} (h : Apart bad S G) : Grown bad S G S G 0 :=
  ⟨subset_rfl, le_rfl, fun _ _ => id, fun _ _ e e' => (nomatch e.symm.trans e'), h⟩
theorem Grown.trans {S S' S''} {G G' G'' : GTable Γ} {k k'} (h : Grown bad S G S' G' k) (h' : Grown bad S' G' S'' G'' k') :
    Grown bad S G S'' G'' (k + k') := by
  refine ⟨h.sub.trans h'.sub, by have := h.card; have := h'.card; omega, fun x y e => h'.keep _ _ (h.keep _ _ e),
    fun x y e e' => ?_, h'.apart⟩
  cases e'' : G' x with
  | none => exact fun m => h'.fresh x y e'' e' (h.sub m)
  | some y' => obtain rfl := Option.some.inj ((h'.keep _ _ e'').symm.trans e'); exact h.fresh _ _ e e''
theorem unif_fp : (unif (Γ.Fp × Γ.W)).map Prod.fst = unif Γ.Fp := ext_mean fun g => by
  rw [mean_map, mean_unif_prod]; simp only [mean_const]
theorem hash_grows (c : Option τ.Id) (a j r) {z : Γ.Net × Table Γ} {S} (h : Apart bad S z.1.G) {t : ℕ} (ht : #S ≤ t) :
    Likely (onTables bad c (.G a j r) z) (fun y => y.2.1.named = z.1.named ∧ y.2.2 = z.2 ∧ y.2.1.G (a, j, r) = some y.1 ∧
      ∃ S', Grown bad S z.1.G S' y.2.1.G 1) (t / Fintype.card Γ.Fp) := by
  rw [tables_G]
  refine .map (likely_elim _ (fun y e => ⟨rfl, rfl, update_self .., S, ?_⟩) fun e =>
    (Likely.avoid _ unif_fp S ht).mono (fun y n => ⟨rfl, rfl, update_self .., insert y.1 S, ?_⟩) le_rfl)
  · simp only [← e, update_eq_self]
    exact { Grown.refl h with card := Nat.le_succ _ }
  show Grown bad S z.1.G (insert y.1 S) (update z.1.G (a, j, r) (some y)) 1
  have old {x y'} (ne : x ≠ (a, j, r)) (k : update z.1.G (a, j, r) (some y) x = some y') : z.1.G x = some y' := by
    rwa [update_of_ne ne] at k
  refine ⟨subset_insert _ _, card_insert_le _ _, fun x y' k => ?_, fun x y' k k' => ?_, fun c' j' r' y' b k => ?_⟩
  · rwa [update_of_ne fun m => by rw [m, e] at k; cases k]
  · by_cases m : x = (a, j, r)
    · rw [m, update_self] at k'; cases k'; exact n
    · rw [old m k'] at k; cases k
  · by_cases m : (c', j', r') = (a, j, r)
    · rw [m, update_self] at k; cases k
      refine ⟨mem_insert_self _ _, fun r'' y'' k' e' => ?_⟩
      by_cases m' : (c', j', r'') = (a, j, r)
      · rw [m', update_self] at k'; exact (Option.some.inj k').symm
      · exact absurd (e' ▸ (h _ _ _ _ b (old m' k')).1) n
    · refine ⟨mem_insert_of_mem (h _ _ _ _ b (old m k)).1, fun r'' y'' k' e' => ?_⟩
      by_cases m' : (c', j', r'') = (a, j, r)
      · rw [m', update_self] at k'; cases k'
        exact absurd (e' ▸ (h _ _ _ _ b (old m k)).1) n
      · exact (h _ _ _ _ b (old m k)).2 _ _ (old m' k') e'
/-- What the table opens the commitment `c` to, at `r`. -/
def valueAt (G : GTable Γ) (a : ρ.At) (j : τ.Id) (c : Γ.Com) (r : Γ.Rnd) : Option ρ.D :=
  (G (ρ.ctx a.1, j, r)).bind fun y => if y.1 = c.1 then Γ.dec (c.2 - y.2) else none
theorem opens_grow (c : Option τ.Id) (a : ρ.At) (L : τ.Id → Γ.Com) (r : τ.Id → Γ.Rnd) {t : ℕ} : ∀ (l : List τ.Id)
    (z : Γ.Net × Table Γ) (S : Finset Γ.Fp), Apart bad S z.1.G → #S + l.length ≤ t →
    Likely (lawWith (onTables bad c) (l.mapM fun j => opened a j (L j) (r j)) z)
      (fun y => y.2.1.named = z.1.named ∧ y.2.2 = z.2 ∧ y.1 = l.map (fun j => valueAt y.2.1.G a j (L j) (r j)) ∧
        ∃ S', Grown bad S z.1.G S' y.2.1.G l.length) (l.length * (t / Fintype.card Γ.Fp))
  | [], z, S, h, _ => (Likely.pure ⟨rfl, rfl, rfl, S, .refl h⟩).mono (fun _ => id) zero_le
  | j :: l, z, S, h, ht => by
    rw [List.length_cons] at ht
    rw [List.mapM_cons, lawWith_seq, opened, lawWith_map, List.length_cons, Nat.cast_succ, add_mul, one_mul,
      add_comm (_ * _), PMF.bind_map]
    erw [lawWith_call]
    refine (hash_grows c (ρ.ctx a.1) j (r j) h (t := t) (by omega)).bind fun y hy => ?_
    obtain ⟨h1, h2, h3, S', h4⟩ := hy
    rw [comp_apply, lawWith_seq, ← add_zero (_ * _)]
    refine (opens_grow c a L r l y.2 S' h4.apart (by have := h4.card; omega)).bind fun y' ⟨k1, k2, k3, S'', k4⟩ =>
      .pure ⟨k1.trans h1, k2.trans h2, ?_, S'', add_comm 1 _ ▸ h4.trans k4⟩
    rw [List.map_cons, ← k3, valueAt, k4.keep _ _ h3]; rfl
theorem extract_congr {G G' : GTable Γ} {a : ρ.At} {j : τ.Id} {c : Γ.Com}
    (h : ∀ y : Γ.Fp × Γ.W, y.1 = c.1 → ((∃ r, G' (ρ.ctx a.1, j, r) = some y) ↔ ∃ r, G (ρ.ctx a.1, j, r) = some y)) :
    extract G' a j c = extract G a j c := by
  have := congrArg (fun P : Γ.Fp × Γ.W → Prop => if h : ∃ y, P y then (Γ.dec (c.2 - h.choose.2)).getD 0 else 0)
    (funext fun y => propext (and_congr_left (h y)))
  unfold extract
  convert this
theorem Grown.extract {S S'} {G G' : GTable Γ} {k} (h : Grown bad S G S' G' k) (a j) {c : Γ.Com} (hc : c.1 ∈ S) :
    extract G' a j c = extract G a j c := extract_congr fun y e => exists_congr fun r => ⟨fun k => by
  cases m : G (ρ.ctx a.1, j, r) with
  | none => exact absurd (e ▸ hc) (h.fresh _ _ m k)
  | some y' => exact (h.keep _ _ m).symm.trans k, h.keep _ _⟩
theorem Apart.extract {S} {G : GTable Γ} (h : Apart bad S G) {a j c r x} (b : bad j) (e : valueAt G a j c r = some x) :
    extract G a j c = x := by
  obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 e
  split_ifs at e with m
  have ex : ∃ y, (∃ r, G (ρ.ctx a.1, j, r) = some y) ∧ y.1 = c.1 := ⟨y, ⟨r, hy⟩, m⟩
  obtain ⟨⟨r', k⟩, k'⟩ := ex.choose_spec
  rw [Channels.extract, dif_pos ex, (h _ _ _ _ b hy).2 _ _ k (k'.trans m.symm), e]; rfl
end Common.Channels
