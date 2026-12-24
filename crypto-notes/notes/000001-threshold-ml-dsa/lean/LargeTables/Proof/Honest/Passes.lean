import LargeTables.Proof.Honest.Run

/-! # An honest batch passes: the start, and the claim -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped ENNReal
namespace Setting
variable {G : Setting} {C' : Finset G.H} {X : G.Profile}
theorem draws_support {s : G.State} (hk : s.1.parties.known.isSome) (hc : ∀ j, s.1.salts.count j = 0) :
    ∀ r ∈ (lawWith (host C' X) (all fun j => call (R := Call.Ans G) (Call.draw j)) s).support,
      (r.2.1.parties = s.1.parties ∧ r.2.1.store = s.1.store ∧ r.2.1.memory = s.1.memory ∧ r.2.2 = s.2) ∧
      ∀ j, r.1 j = r.2.1.salts.newest j ∧ (r.1 j).isSome ∧ r.2.1.salts.count j = 1 := by
  refine all_inv (Q := fun u : G.State => u.1.parties = s.1.parties ∧ u.1.store = s.1.store ∧ u.1.memory = s.1.memory ∧ u.2 = s.2)
    (pre := fun j (u : G.State) => u.1.salts.count j = 0)
    (post := fun j (b : Option G.Dg) (u : G.State) => b = u.1.salts.newest j ∧ b.isSome ∧ u.1.salts.count j = 1) ?_ ⟨rfl, rfl, rfl, rfl⟩ hc
  intro j u q c r hr
  simp only [lawWith_call, host, under, engine, q.1, hk, notMem_empty, not_false_eq_true, and_self, if_true, lawWith_map, lawWith_sample, PMF.map_comp,
    PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr
  refine ⟨⟨rfl, q.2⟩, by simp [Salts.draw, c], fun l hl => ?_⟩
  simp [Salts.draw, hl]
theorem host_start {s : G.Real} {j : G.H} {x : G.Name} {y : G.Request} (hx : X x = some y) (hs : s.salts.newest j = some (y.salt j))
    (hg : ∀ ρ w, (y.prog.given j s.store (s.memory j) ρ w).isSome) (p : G.Priv) (T) : host C' X (.start j x p) (s, T) =
    (ro (Hash.law G) (.name x) T).map fun a =>
      let L : G.Live := { prog := y.prog, rid := a.1, priv := p, given := fun ρ w => (y.prog.given j s.store (s.memory j) ρ w).getD 0 }
      (some (a.1, L.message (s.parties.table ∅ C' y.prog) j), { s with
        parties := { s.parties with runs := put s.parties.runs j (s.salts.count j) (.live L) }, salts := s.salts.spend j }, a.2) := by
  simp only [host, under, engine, hx, hs, hg, implies_true, and_self, if_true, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
/-- The batch, from a state with fixed streams and stored wires. -/
theorem batch_le {P : G.Program} {B : Finset G.H} {fix} {ask : (G.H → G.Dg) → G.Name} {priv} (ok : G.Ok) (g : P.Good) (hc : P.Corrects fix) (hB : #B = G.f)
    (hX : ∀ s, X (ask s) = some ⟨P, s⟩) {s : G.State} (hk : s.1.parties.known.isSome) (h0 : ∀ j, s.1.salts.count j = 0) (hT : s.2 = fun _ => none)
    (hm : s.1.memory = fun _ _ _ _ => none) (hs : ∀ ρ a y, s.1.store ρ a = some y → (G.kind ρ).Fits univ (G.f + #(G.storedAt ρ a) - 1) y)
    (hg : ∀ j ρ x, (P.given j s.1.store (fun _ _ _ => none) ρ x).isSome) :
    mean (lawWith (host C' X) (batch P B fix ask priv 1) s) (fun r => ind (¬ ∀ j, r.1 j ≠ none)) ≤ P.height * .ofReal (15 * P.load) := by
  haveI : Nonempty G.H := Fintype.card_pos_iff.1 (by have := ok.holders; omega)
  rw [batch, mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  obtain ⟨⟨e1, e2, e3, e4⟩, h⟩ := draws_support hk h0 r hr
  obtain ⟨salt, u, T⟩ := r
  simp only at e1 e2 e3 e4 h
  set σ := fun j => (salt j).getD (Classical.arbitrary _)
  have new (j) : u.salts.newest j = some (σ j) := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (h j).2.1
    simp only [σ, ← (h j).1, e, Option.getD_some]
  have giv (j ρ w) : (P.given j u.store (u.memory j) ρ w).isSome := by rw [e2, e3, hm]; exact hg j ρ w
  rw [mean_lawWith_seq, all_first ((ro (Hash.law G) (.name (ask σ)) T).map fun a => (u, a.2)) fun j ψ => ?_, mean_map]
  swap
  · simp only [lawWith_call, host_start (hX σ) (new j) (giv j), mean_map]
    refine mean_congr _ fun a ha => ?_
    rw [ro_some _ (v := a.1) (by rw [(mem_ro _ ha).1]; simp), mean_pure]
  refine mean_le _ fun a ha => mean_le _ fun r hr => ?_
  have eT := (mem_ro _ ha).1
  let t := u.parties.table ∅ C' P
  let F : G.Fixed := ⟨P, B, t, a.1, priv, fun j ρ w => (P.given j u.store (u.memory j) ρ w).getD 0, fix a.1 fun l => P.list a.1 l (t.deal a.1, priv l)⟩
  let M : G.Moving := ⟨0, 0, 0, [], a.1, 0⟩
  obtain ⟨q, p⟩ := all_inv (Q := fun v : G.State => v.2 = a.2 ∧ v.1.parties.table ∅ C' P = t ∧ v.1.store = u.store ∧ v.1.memory = u.memory)
    (pre := fun j (v : G.State) => v.1.salts.newest j = some (σ j) ∧ v.1.salts.count j = 1)
    (post := fun j (b : Option (G.Dg × G.Sent)) (v : G.State) => b = some (a.1, F.msgs M j) ∧ v.1.parties.runs j 1 = .live (F.live M j)) (by
      rintro j ⟨v, T'⟩ ⟨rfl, q1, q2, q3⟩ ⟨n, c⟩ r hr
      simp only at q1 q2 q3 n c
      rw [lawWith_call, host_start (hX σ) n (by rw [q2, q3]; exact giv j), ro_some _ (v := a.1) (by rw [eT]; simp), PMF.pure_map,
        PMF.mem_support_pure_iff] at hr
      subst hr
      refine ⟨⟨rfl, q1, q2, q3⟩, ⟨by simp only [q1, q2, q3]; rfl, by simp only [c, put_self, q2, q3]; rfl⟩, fun l hl => ?_⟩
      simp [Salts.spend, put_ne _ hl, hl]) (s := (u, a.2)) ⟨rfl, rfl, rfl, rfl⟩ (fun j => ⟨new j, (h j).2.2⟩) r hr
  have d := g.depth
  have okF : F.Ok := ⟨ok, g, hB, hc _ _ _, fun ρ x hx => by
    have k (j) := giv j ρ x
    rcases hx with ⟨l, e⟩ | ⟨ρ', g', x', m, e⟩ <;> simp only [F] at e <;> simp only [F, Program.given, e3, hm, e] at k ⊢
    · have k := k (Classical.arbitrary _)
      split_ifs at k ⊢ with c
      · obtain ⟨y, ey⟩ := Option.isSome_iff_exists.1 (Option.isSome_map ▸ k)
        simpa only [ey, Option.map_some, Option.getD_some, Ring.Shape.deg, ← c] using hs ρ l y (e2 ▸ ey)
      · simp at k
    · simpa using k (Classical.arbitrary _)⟩
  have inv : F.Inv M := ⟨Fixed.alg_zero okF _, rfl, fun c => absurd rfl c, fun c => by simp [M] at c, fun c => by simp [M] at c⟩
  have := Fixed.fails_le (C' := C') (X := X) okF (P.depth + P.height + 4) M r.2 (by simp only [M, Fixed.levels, F]; omega) inv ⟨q.2.1, fun j => (p j).2⟩
    fun n _ g e => by rw [q.1, eT, update_of_ne (show Hash.chain n g e ≠ .name _ from nofun), e4, hT]
  refine le_trans (le_of_eq ?_) (this.trans (by gcongr; exact min_le_right ..))
  simp only [fun j => (p j).1, Option.map_some, Option.getD_some]
  rfl
end Setting

theorem Proof.passes : Passes := by
  intro G C' B X P fix ask priv known stores ok g hc hB hX hg
  have load : 0 ≤ P.load := sum_nonneg fun _ _ => by positivity
  rw [sub_le_comm, ← Env.pr_not]
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [Env.law_true]
  refine mean_le _ fun s hs => ?_
  obtain ⟨t, -, hs⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
  obtain rfl := (PMF.mem_support_pure_iff ..).1 hT
  show mean (lawWith (Setting.host C' X) _ (({ parties := { hid := t } }, fun _ => none) : G.State)) (fun r : Prop × G.State => ind r.1) ≤ _
  rw [mean_lawWith_map, mean_lawWith_call_seq]
  simp only [under, Setting.engine, lawWith_pure, PMF.pure_map, mean_pure]
  rw [mean_lawWith_seq]
  refine mean_le _ fun r hr => ?_
  rw [Setting.stores_support (C' := C') (X := X) stores _ r hr, mean_lawWith_seq]
  simp only [mean_lawWith_pure]
  refine (Setting.batch_le (C' := C') ok g hc hB hX rfl (fun _ => rfl) rfl rfl (Setting.store_fits _ fun _ _ _ e => by simp at e) hg).trans ?_
  rw [show 15 * (G.top : ℝ) * P.load = G.top * (15 * P.load) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr; exact g.height_le

end LargeTables
