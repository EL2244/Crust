import LargeTables.Witness.Honest.AnywhereRounds

/-! # An honest batch passes from any state -/
noncomputable section
namespace LargeTables.Setting
open Finset Function Classical Common SeedEngine Program Witness.Honest
open scoped ENNReal
variable {G : Setting} {C' : Finset G.H} {X : G.Profile}

/-- The first call fixes the entry of the first holder. -/
theorem all_head {S β : Type} [Inhabited β] {h : (c : G.Call) → S → PMF (Call.Ans G c × S)} {f : G.H → Prog G.Call (Call.Ans G) β} {j L}
    (e : (univ : Finset G.H).toList = j :: L) (s : S) (φ : β → ℝ≥0∞) :
    mean (lawWith h (all f) s) (fun r => φ (r.1 j)) = mean (lawWith h (f j) s) fun r => φ r.1 := by
  have keep (L : List G.H) (hL : j ∉ L) : ∀ (y : G.H → β) s, ∀ r ∈ (lawWith h (L.foldlM (fun y j => update y j <$> f j) y) s).support, r.1 j = y j := by
    induction L with
    | nil => intro y s r hr; rw [mem_lawWith_pure.1 hr]
    | cons l L ih =>
      intro y s r hr
      rw [List.foldlM_cons] at hr
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x', -, rfl⟩ := mem_lawWith_map.1 hx
      rw [ih (fun k => hL (List.mem_cons_of_mem _ k)) _ _ r hr]; exact update_of_ne (fun k => hL (by simp [k])) ..
  have nd := nodup_toList (univ : Finset G.H)
  rw [e] at nd
  simp only [all, e, List.foldlM_cons, mean_lawWith_seq, mean_lawWith_map]
  refine mean_congr _ fun r _ => (mean_congr _ fun x hx => ?_).trans (mean_const ..)
  rw [keep L (List.nodup_cons.1 nd).1 _ _ x hx, update_self]
theorem results_on {s : G.State} (n : ℕ) : ∀ r ∈ (lawWith (host C' X) (all fun j => call (R := Call.Ans G) (Call.result j n)) s).support,
    r.2 = s ∧ ∀ j, r.1 j = s.1.parties.result ∅ C' j n := by
  refine all_inv (Q := fun u => u = s) (pre := fun _ _ => True) (post := fun j b _ => b = s.1.parties.result ∅ C' j n) ?_ rfl fun _ => trivial
  rintro j u rfl - r hr
  simp only [lawWith_call, host, under, engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
  subst hr
  exact ⟨rfl, rfl, fun _ _ => ⟨id, fun _ => id⟩⟩
/-- The start that the words and the given wires hold. -/
def Fixed.start (F : G.Fixed) : G.Vals :=
  (fun ρ x => match F.P.role ρ x with
    | .stored _ | .carried .. => (F.P.shape ρ x).values univ (F.given · ρ x)
    | .known y => y
    | .drawn | .kept _ | .chosen _ => (F.P.shape ρ x).values univ (F.word ρ (.prog x))
    | _ => 0, fun ρ l s => (G.kind G.bit).out ((G.down ρ l).red (slotsOf ρ (F.word ρ (.seed l)) s)))
theorem Fixed.match_start (F : G.Fixed) : F.Match F.start := by
  refine ⟨fun ρ x hx => ?_, fun ρ x y e => by simp only [start, e], fun ρ x hx => ⟨0, ?_⟩, fun _ _ _ _ _ => rfl⟩
  · rcases hx with ⟨l, e⟩ | ⟨_, _, _, _, e⟩ <;> simp only [start, e]
  · have z : units F.P x 0 = 0 := sum_eq_zero fun v _ => by cases F.P.value ρ v <;> simp
    rw [z, add_zero]
    cases e : F.P.role ρ x <;> simp only [start, e, Program.slice, ne_eq, not_true] at hx ⊢
theorem starts_start {P : G.Program} {B fix priv} {s : G.Real} {rid} (ok : (fixedOf C' P B fix priv s rid).Ok) :
    Starts P s.store s.memory priv (fixedOf C' P B fix priv s rid).start := by
  intro ρ x
  have two := (ok.good.wires ρ x).2.2
  have w := ok.words ρ
  have e' : (fixedOf C' P B fix priv s rid).P = P := rfl
  cases e : P.role ρ x <;> simp only [Fixed.start, e', e] at two ⊢
  · rfl
  · rfl
  · exact (w.1 (.prog x) ⟨by simp [e', Program.slice, e], nofun, nofun⟩).2
  · exact w.2.1 x _ e
  · exact (w.1 (.prog x) ⟨by simp only [e', Program.slice, e]; omega, nofun, nofun⟩).2
end LargeTables.Setting

namespace LargeTables.Witness.Honest
open Finset Function Classical Common SeedEngine LargeTables.Setting
open scoped ENNReal
/-- From any state in which the holders hold the given wires, a batch passes at all holders with one digest and true outputs, but for the stated chance. -/
theorem passesAnywhere : PassesAnywhere := by
  intro G C' B X P fix ask priv n c s ok g hc hB hC hX hk hn hg size
  haveI : Nonempty G.H := Fintype.card_pos_iff.1 (by have := ok.holders; omega)
  let ε : ℝ≥0∞ := (c + G.top + 6 : ℕ) / Fintype.card G.Dg
  have small {k : ℕ} (h : k ≤ c + G.top + 6) : (k / Fintype.card G.Dg : ℝ≥0∞) ≤ ε := by simp only [ε]; gcongr
  have top := g.height_le
  have load : 0 ≤ P.load := sum_nonneg fun _ _ => by positivity
  suffices _ ≤ ((G.top * .ofReal (15 * P.load) + (G.top + 1 : ℕ) * ε) + ε) + ε by
    refine this.trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), show 15 * (G.top : ℝ) * P.load = G.top * (15 * P.load) by ring,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_div_assoc, ENNReal.ofReal_mul (p := (G.top : ℝ) + 6) (by positivity),
      ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, add_assoc, add_assoc]
    have a : ENNReal.ofReal ((G.top : ℝ) + 6) = (G.top + 6 : ℕ) := by rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    have b : ENNReal.ofReal ((c : ℝ) + G.top + 6) = (c + G.top + 6 : ℕ) := by rw [← ENNReal.ofReal_natCast]; push_cast; rfl
    rw [a, b]
    gcongr
    calc _ = (G.top + 3 : ℕ) * ε := by push_cast; ring
      _ ≤ _ := by gcongr; omega
  obtain ⟨j₀, L, hL⟩ : ∃ j L, (univ : Finset G.H).toList = j :: L := by
    rcases e : (univ : Finset G.H).toList with _ | ⟨j, l⟩
    exacts [absurd (toList_eq_nil.1 e) univ_nonempty.ne_empty, ⟨j, l, rfl⟩]
  let φ : G.Hash → G.Dg := fun | .name x => ((X x).map (·.salt j₀)).getD (Classical.arbitrary _) | _ => Classical.arbitrary _
  rw [batch, mean_lawWith_seq]
  refine (mean_le_add_bad _ (g' := fun _ => _) (B := fun r => (r.1 j₀).getD (Classical.arbitrary _) ∈ φ '' Tab.dom s.2) (fun _ => mean_ind_le_one ..)
    fun r hr new => ?_).trans (add_le_add (mean_const ..).le ?_)
  swap
  · rw [all_head hL s fun b : Option G.Dg => ind (b.getD (Classical.arbitrary _) ∈ φ '' Tab.dom s.2)]
    simp only [lawWith_call, host, under, engine, hk, notMem_empty, not_false_eq_true, and_self, if_true, lawWith_map, lawWith_sample, mean_map, Option.getD_some]
    exact (mean_unif_set _ c ((Set.encard_image_le _ _).trans size)).trans (small (by omega))
  obtain ⟨⟨e1, e2, e3, e4⟩, h⟩ := draws_on hk hn r hr
  obtain ⟨salt, u, T⟩ := r
  simp only at e1 e2 e3 e4 h new
  subst e4
  set σ := fun j => (salt j).getD (Classical.arbitrary _)
  have fresh : s.2 (.name (ask σ)) = none := by
    by_contra k
    exact new ⟨_, k, by simp only [φ, hX, Option.map_some, Option.getD_some]; rfl⟩
  have now (j) : u.salts.newest j = some (σ j) ∧ u.salts.count j = n + 1 := by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (h j).2.1
    exact ⟨by simp only [σ, ← (h j).1, e, Option.getD_some], (h j).2.2⟩
  have hg' : Given P u.store u.memory := by rwa [e2, e3]
  rw [mean_lawWith_seq, all_first ((ro (Hash.law G) (.name (ask σ)) s.2).map fun a => (u, a.2)) fun j ψ => ?_, mean_map]
  swap
  · simp only [lawWith_call, host_start (hX σ) (now j).1 (hg'.1 j), mean_map]
    refine mean_congr _ fun a ha => ?_
    rw [ro_some _ (v := a.1) (by rw [(mem_ro _ ha).1]; simp), mean_pure]
  rw [ro_none _ fresh, mean_map]
  refine (mean_le_add_bad _ (g' := fun _ => _) (B := fun rid : G.Dg => Asked s.2 rid) (fun _ => mean_le_one _ fun _ => mean_ind_le_one ..)
    fun rid _ quiet => mean_le _ fun r hr => ?_).trans (add_le_add (mean_const ..).le ((mean_asked size).trans (small (by omega))))
  obtain ⟨⟨y0, y1, y2, y3, y4, -⟩, y6, y7⟩ := starts_on (B := B) (fix := fix) (rid := rid) (hX σ) (ro_some _ (by simp)) now hg'.1 r hr
  obtain ⟨okF, hold⟩ := fixedOf_ok (C' := C') (priv := priv) (rid := rid) ok g hc hB hg'
  have := Fixed.misses_le (C' := C') (X := X) okF r.2.1 (c + 1) (P.depth + P.height + 4) (Setting.opening rid) r.2 (by simp only [Setting.opening, Fixed.levels, fixedOf]; omega)
    hold y7 ⟨rfl, rfl, rfl, rfl⟩ rfl fun _ => ⟨fun e => by
      rw [y0]; refine (update_of_ne (show Hash.chain _ _ e ≠ .name (ask σ) from nofun) ..).trans ?_; by_contra k; exact quiet ⟨_, _, k⟩, by
      rw [y0]; exact (Tab.size_update_le ..).trans ((add_le_add size le_rfl).trans_eq (by simp [Setting.opening]))⟩
  refine le_trans ?_ (this.trans (add_le_add (by gcongr; exacts [(min_le_right ..).trans top, le_rfl])
    (mul_le_mul' (by exact_mod_cast (min_le_right ..).trans (Nat.succ_le_succ top)) (small (by show c + 1 + P.height ≤ _; omega)))))
  simp only [y6, Option.map_some, Option.getD_some]
  rw [mean_lawWith_seq]
  refine mean_mono _ fun v _ => mean_le _ fun z hz => ind_mono fun no ⟨d, _, M, _, alg, made, k⟩ => no ?_
  obtain ⟨z1, z2⟩ := results_on _ z hz
  have out (j) := Fixed.outs_eq okF alg made (Fixed.match_start _) hC j
  exact ⟨d, _, _, e2 ▸ e3 ▸ starts_start okF, fun j => ⟨by rw [z2, (k j).1, out]; rfl, by rw [z1, (k j).2, update_self, out]; rfl⟩⟩
end LargeTables.Witness.Honest
