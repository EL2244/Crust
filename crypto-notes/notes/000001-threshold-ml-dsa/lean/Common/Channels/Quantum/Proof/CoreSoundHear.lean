import Common.Channels.Quantum.Proof.CoreSoundInv
/-! # The tests on a reply, on a full table -/
noncomputable section
namespace Common.Channels.Fixed
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {ρ : Rounds τ.Id} {Γ : Suite ρ} {g : Whole Γ} {bad : τ.Id → Prop}
  {loc : τ.Id → Γ.Local} {cur : τ.Id → Option Γ.Proof} {b : Board ρ} {z : Γ.Net × Table Γ}
  {opened : Γ.View → τ.Id → Option ρ.D} {side : ρ.At → τ.Id → ρ.D} {i : τ.Id}
  {shown : Γ.View → τ.Id → Option ρ.V} {w : Extra Γ}

theorem hash_full (c : Option τ.Id) (a j r) {z : Γ.Net × Table Γ} {y} (h : z.1.G (a, j, r) = some y) :
    onTables bad c (.G a j r) z = .pure (y, z) := by
  rw [tables_G, h, Option.elim, PMF.pure_map, ← h, update_eq_self]
theorem opens_full (c : Option τ.Id) (a : ρ.At) (L : τ.Id → Γ.Com) (r : τ.Id → Γ.Rnd) : ∀ (l : List τ.Id)
    (z : Γ.Net × Table Γ), (∀ x, (z.1.G x).isSome) → lawWith (onTables bad c) (l.mapM fun j => Suite.opened a j (L j) (r j)) z =
      .pure (l.map fun j => valueAt z.1.G a j (L j) (r j), z)
  | [], _, _ => rfl
  | j :: l, z, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (h (ρ.ctx a.1, j, r j))
    rw [List.mapM_cons, lawWith_seq, Suite.opened, lawWith_map]
    erw [lawWith_call]
    rw [hash_full c _ _ _ hy, PMF.pure_map, PMF.pure_bind, lawWith_seq, opens_full c a L r l z h, PMF.pure_bind, List.map_cons,
      valueAt, hy]
    rfl
variable (hi : ¬ bad i) (h : Sure g bad loc cur b z.1.G z.2 opened side)
include hi h
theorem tagged_likely (lab : τ.Id → Label Γ.Fp Γ.W Γ.Rnd) (v : Γ.View) (tags : τ.Id → Γ.Tag) (hd : ¬ (loc i).dead v.1)
    (hN : #v.1.2 ≤ ρ.N) : Likely (lawWith (onTables bad (some i)) (tagged i lab v tags) z) (fun r => r.2.1 = z.1 ∧
      (∀ x, (r.2.2 x).isSome → (z.2 x).isSome ∨ x.2.2.2.1 = i ∧ x.2.2.2.2 = v ∧ (r.1 → Made (loc x.2.2.1) v x.2.1)) ∧
      (r.1 → ∀ j ∈ honest bad v.1.2, j ≠ i → Made (loc j) v (lab j)) ∧
      (∀ x, (r.2.2 x).isSome → (z.2 x).isSome ∨ x.2.2.2.1 = i ∧ x.2.2.2.2 = v ∧ ¬ r.1) ∧
      (r.1 → ∀ j ∈ honest bad v.1.2, j ≠ i → (z.2 (Γ.handle i j (lab j, j, i, v), lab j, j, i, v)).isSome)) (ρ.N * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹) := by
  rw [tagged, lawWith_map]
  refine .map (((streams_add hi (fun _ => (·.2.2)) (fun j => (lab j, j, i, v)) _ z).and
    (streams_match hi (fun j => (lab j, j, i, v)) (fun _ => rfl) tags _ (sort_nodup ..) z)).mono (fun r ⟨⟨h1, h2⟩, h3⟩ => ?_) ?_)
  · have made (ok : r.1 = listOf (v.1.2.erase i) tags) (j) (hj : j ∈ (v.1.2.erase i).sort (· ≤ ·)) (g : ¬ bad j) :
        Made (loc j) v (lab j) := (h.tags _ (h3 ok j hj g)).resolve_right hd
    refine ⟨h1, fun x hx => (h2 x hx).imp id fun ⟨j, hj, g, e⟩ => ?_, fun ok j hj ne =>
      made ok j ((mem_sort _).2 (mem_erase.2 ⟨ne, (mem_filter.1 hj).1⟩)) (mem_filter.1 hj).2,
      fun x hx => (h2 x hx).elim .inl fun ⟨j, hj, g, e⟩ => ?_, fun ok j hj ne =>
      h3 ok j ((mem_sort _).2 (mem_erase.2 ⟨ne, (mem_filter.1 hj).1⟩)) (mem_filter.1 hj).2⟩
    · subst e; exact (Classical.em _).imp (fun ok => h3 ok j hj g) fun ok => ⟨rfl, rfl, ok⟩
    · rw [e]; exact ⟨rfl, rfl, fun ok => made ok j hj g⟩
  · rw [zero_add, length_sort]
    gcongr
    exact (card_erase_le).trans hN
/-- What holds after party `i` has tested the reply `e`, with the verdict `r.1.1`, its state `r.1.2` and the tables `r.2`. -/
structure Heard (bad : τ.Id → Prop) (loc : τ.Id → Γ.Local) (z : Γ.Net × Table Γ) (i : τ.Id) (e : Γ.Proof)
    (r : (Prop × Γ.Local) × Γ.Net × Table Γ) : Prop where
  same : r.1.2.sent = (loc i).sent ∧ r.1.2.used = (loc i).used ∧ r.1.2.own = (loc i).own ∧ r.1.2.got = (loc i).got
  dead : ∀ a, (loc i).dead a → r.1.2.dead a
  tags : ∀ x, (r.2.2 x).isSome → (z.2 x).isSome ∨ Made (loc x.2.2.1) x.2.2.2.2 x.2.1 ∨ x.2.2.2.1 = i ∧ r.1.2.dead x.2.2.2.2.1
  net : r.2.1 = z.1
  listed : ∀ a L tags, e = .commitments a L tags → r.1.1 → ((loc i).own a).isSome ∧ #a.2 ≤ ρ.N ∧
    ∃ h, ∀ j ∈ honest bad a.2, ∃ r, (loc j).own a = some (h, L j, r)
  fresh : ∀ x, (r.2.2 x).isSome → (z.2 x).isSome ∨ x.2.2.2.1 = i ∧ r.1.2.dead x.2.2.2.2.1
  opened : ∀ a ∈ e.passes, r.1.1 → (¬ (loc i).dead a ∧ ∃ past, ∀ j ∈ honest bad a.2,
      (z.2 (Γ.handle i j (.passed, j, i, a, past), .passed, j, i, a, past)).isSome) ∨ ∃ (hist : Γ.Hist) (L : τ.Id → Γ.Com) (o : τ.Id → Γ.Rnd),
    (∀ j ∈ honest bad a.2, Made (loc j) (a, hist ++ [.inl (listOf a.2 L)]) (.opening (o j))) ∧
    (∀ j ∈ a.2, (valueAt r.2.1.G a j (L j) (o j)).isSome) ∧ ∑ j ∈ a.2, (valueAt r.2.1.G a j (L j) (o j)).getD 0 = 0
omit hi h in
theorem Heard.no (e : Γ.Proof) : Heard bad loc z i e ((False, loc i), z) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => id, fun _ m => .inl m, rfl,
    fun _ _ _ _ => False.elim, fun _ m => .inl m, fun _ _ => False.elim⟩
theorem hear_likely (sh : Shape loc cur b shown opened w) (e : Γ.Proof) :
    Likely (lawWith (onTables bad (some i)) (hear i (loc i) e) z) (Heard bad loc z i e)
      (ρ.N * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹) := by
  have no := (Likely.pure (Heard.no (bad := bad) (loc := loc) (z := z) (i := i) e)).mono (fun _ => id)
    (zero_le : _ ≤ ρ.N * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹)
  cases e with
  | none => exact no
  | commitments a L tags =>
    rw [hear]
    split
    swap
    · exact no
    rename_i hist c r₀ o
    split_ifs with d
    · exact no
    have hN := member_size (sh.own _ _ _ _ _ o).1
    rw [lawWith_seq]
    refine ((tagged_likely hi h _ (a, hist) tags (not_or.1 d).1 hN).bind fun r ⟨h1, h2, h3, h4, _⟩ => .pure ?_).mono (fun _ => id)
      (by rw [add_zero])
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl, fun x hx => (h2 x hx).imp id fun m => ?_,
      h1,
      fun _ _ _ e ok => ?_, fun x hx => (h4 x hx).imp id fun m => ⟨m.1, .inr ⟨by rw [m.2.1], fun k => m.2.2 k.1⟩⟩, nofun⟩
    · by_cases ok : r.1
      · exact .inl (m.2.1 ▸ m.2.2 ok)
      · exact .inr ⟨m.1, .inr ⟨by rw [m.2.1], fun k => ok k.1⟩⟩
    · cases e
      refine ⟨by rw [o]; rfl, hN, hist, fun j hj => ?_⟩
      by_cases n : j = i
      · exact ⟨r₀, by rw [n, o, ok.2]⟩
      · exact h3 ok.1 j hj n
  | passed a tags past =>
    rw [hear]
    split_ifs with d
    · exact no
    simp only [not_or] at d
    rw [lawWith_map]
    refine .map ((tagged_likely hi h _ (a, past) tags d.2.2.2 ((card_le_card subset_union_left).trans (not_lt.1 d.2.2.1))).mono
      (fun r ⟨h1, _, _, h4, h5⟩ => ?_) le_rfl)
    have f (x) (hx) := (h4 x hx).imp id fun m => And.intro m.1 (Or.inr (a := (loc i).dead x.2.2.2.2.1) (And.intro (congrArg Prod.fst m.2.1) m.2.2))
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl, fun x hx => (f x hx).imp id .inr,
      h1, nofun, f, fun a' ha ok => ?_⟩
    obtain rfl : a = a' := Option.some.inj ha
    exact .inl ⟨d.2.2.2, past, fun j hj => h5 ok j hj fun e => d.1 (e ▸ (mem_filter.1 hj).1)⟩
  | openings a o tags =>
    rw [hear]
    split
    swap
    · exact no
    rename_i hist L' hb
    split_ifs with d
    · exact no
    have hN : #a.2 ≤ ρ.N ∧ (i ∈ a.2 → Made (loc i) (a, hist ++ [.inl (listOf a.2 L')]) (.opening (o i))) := by
      rw [Local.basis] at hb
      split_ifs at hb with c
      refine ⟨(card_le_card subset_union_left).trans (not_lt.1 c), fun _ => ?_⟩
      obtain ⟨⟨h', c₀, r'⟩, e, e'⟩ := Option.bind_eq_some_iff.1 hb
      split_ifs at e' with m
      obtain ⟨L'', g, e''⟩ := Option.map_eq_some_iff.1 e'
      cases e''
      exact ⟨_, c₀, _, by rw [e, m], g, rfl⟩
    rw [lawWith_seq, ← add_zero (_ * _)]
    refine (tagged_likely hi h _ (a, _) tags d hN.1).bind fun r hr => ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := hr
    rw [lawWith_seq]
    rw [opens_full (some i) a L' o _ r.2 (h1 ▸ h.pinned.1), PMF.pure_bind]
    refine .pure ?_
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ => .inl, fun x hx => (h2 x hx).imp id fun m => ?_,
      h1, nofun,
      fun x hx => (h4 x hx).imp id fun m => ⟨m.1, .inr ⟨by rw [m.2.1], fun k => m.2.2 k.1⟩⟩, fun a' ha ok => ?_⟩
    · by_cases ok : r.1
      · exact .inl (m.2.1 ▸ m.2.2 ok)
      · exact .inr ⟨m.1, .inr ⟨by rw [m.2.1], fun k => ok k.1⟩⟩
    · obtain rfl : a = a' := Option.some.inj ha
      obtain ⟨ok, all, zero⟩ := ok
      refine .inr ⟨hist, L', o, fun j hj => ?_, fun j hj => all _ (List.mem_map_of_mem ((mem_sort _).2 hj)), ?_⟩
      · by_cases n : j = i
        · exact n ▸ hN.2 (n ▸ (mem_filter.1 hj).1)
        · exact h3 ok j hj n
      · rw [List.map_map, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset] at zero
        exact zero
end Common.Channels.Fixed
