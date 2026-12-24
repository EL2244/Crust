import ExactSeeds.Joined.Proof.CarriesDefs
import ExactSeeds.Proof.RunsCarry
import ExactSeeds.Proof.RulesMarks
/-! # The outputs on the values of two batches have the law of the steps on true values -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
namespace Values
open Classical Finset Function Common Completes
open ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal

/-- A test that reads the first draw only. -/
theorem mean_many_head {α : Type} (p : PMF α) (d : α) {n : ℕ} (hn : 1 ≤ n) (g : α → ℝ≥0∞) :
    mean (many n p d) (fun v => g (v 0)) = mean p g := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [many_succ, mean_bind, mean_map, ExactSeeds.Proof.Loop.cons, mean_const]

variable {E : Scene} {r : RunReq E.Γ.N} {h : Held E.ρ}
/-- A run on one wired attempt gives the standard's pass on its nonce. -/
theorem output_single (h1 : size E.s.1 ≤ 4) (h2 : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) {a : Name} (e : r.attempts = [a])
    (some' : 1 ≤ r.gates.length) (w : Wired E.Γ.σ E.a.2 h a) (range : ∀ i, -524287 ≤ h.nonce a i ∧ h.nonce a i ≤ 524288)
    (gates : ∀ x ∈ r.gates, ∀ p, 0 ≤ h.gate x p ∧ h.gate x p ≤ E.Γ.setting.B) :
    output r h = capped E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce a) := by
  have o := output_eq (E := E) (r := r) (h := h) ExactSeeds.Proof.marks h2 small (by simpa [e] using w) gates
  rw [e, List.map_singleton, inTurn_first h1 h2 _ _ (by simpa using range) (fun y hy => ?_) (by simpa using some')] at o
  · rw [← Prog.ret.inj o, List.findSome?_singleton]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact gates x hx
theorem capped_marked {H σ A s mu} {y : Vec 5 ℤ} (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
    (range : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (c : ¬ LowClear H σ A s mu y) : capped H σ A s mu y = none :=
  Prog.ret.inj ((honest_capped (B := 0) (m := 0) h1 h2 range fun _ => ⟨le_rfl, le_rfl⟩).symm.trans (honest_marked (fun d => c d.1) _))
end Values

open Classical Common Completes Carry.Values Setup ExactSeeds.Proof ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop in
open scoped ENNReal in
theorem outputs : Outputs := by
  intro Γ G J h H _ C _ a s _ k' S x z l e F Z _ h1 h2 φ E
  obtain ⟨u, -, -, fresh, -⟩ := Z.attempts
  have small := small_of_valid S.runs.profile
  have one : x.y.r.attempts = [((0, 0), (0, 0))] := F.attempts.1
  have req : x.request.attempts = [(0, 0)] := by simp [Setup.Session.request, one]
  have some' : 1 ≤ x.request.gates.length := by simpa [Setup.Session.request] using F.sizes.2.1
  let c := capped H Γ.σ a.2 s (E.mu x.msg)
  have gate (named : ℕ → Vec 6 ℤ) (range : ∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) (kp f m ω ζ) :
      ∀ y ∈ x.request.gates, y.1 = 0 ∧ ∀ p, 0 ≤ (laid E (batchOf x) 0 named (Held.empty _) kp f m ω ζ).gate y p ∧
        (laid E (batchOf x) 0 named (Held.empty _) kp f m ω ζ).gate y p ≤ Γ.setting.B := fun y hy => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact ⟨rfl, gate_range (range i) (m i)⟩
  refine ⟨fun w => if w.kept (0, 0) ∈ (nonce 3).support then mean (nonce 2) fun f => φ (c (join (w.kept (0, 0)) f)) else ⊤, ?_, ?_⟩
  · rintro w ⟨named, kp, f, m, ω, ζ, range, rfl⟩ y named' -
    beta_reduce
    split_ifs with k0
    swap
    · exact le_top
    rw [go_eq, ← mean_many_head (nonce 2) 0 (n := (secondOf x z).fresh) fresh]
    simp only [law_bind, mean_bind, law_pure, mean_pure]
    refine mean_le _ fun kp' _ => mean_mono _ fun f' hf' => mean_le _ fun m' _ => mean_le _ fun ω' _ => mean_le _ fun ζ' _ => ?_
    obtain ⟨wired, en⟩ := wired_laid (E := E) (q := secondOf x z) (b := 1) (named := named') (k := kp') (f := f') (g := m') (ω := ω')
      (ζ := ζ') (h := laid E (batchOf x) 0 named (Held.empty _) kp f m ω ζ) (i := 0) (y := (0, 0)) (j := 0) one_pos rfl
      (keptLaid_old (by simp) keptLaid_new)
    have out := output_single (E := E) (r := x.repeated) h1 h2 small rfl some' wired
      (en ▸ join_range k0 (mem_many hf' 0 fresh)) fun y hy p => by
        obtain ⟨z0, g⟩ := gate named range kp f m ω ζ y hy
        simpa only [laid, grown, here, z0, zero_ne_one, if_false] using g p
    rw [out, en]
    exact le_rfl
  · intro gives y named range
    have key kp (hk : kp ∈ (many (batchOf x).kept (nonce 3) 0).support) f (hf : f ∈ (many (batchOf x).fresh (nonce 2) 0).support) m ω ζ :
        let w := laid E (batchOf x) 0 named (Held.empty _) kp f m ω ζ
        (if Early H C 2 s x w then (if gives then (if w.kept (0, 0) ∈ (nonce 3).support then
          mean (nonce 2) fun f => φ (c (join (w.kept (0, 0)) f)) else ⊤) else φ none) else φ (output (E := E) x.request w)) =
        if LowClear H Γ.σ a.2 s (E.mu x.msg) (join (kp 0) (f 0)) then φ (c (join (kp 0) (f 0)))
        else if gives then mean (nonce 2) fun f => φ (c (join (kp 0) f)) else φ none := by
      intro w
      have k0 := mem_many hk 0 F.attempts.2.1
      obtain ⟨wired, en⟩ : Wired Γ.σ a.2 w (0, 0) ∧ w.nonce (0, 0) = join (kp 0) (f 0) :=
        wired_laid (E := E) (q := batchOf x) (b := 0) (i := 0) (y := (0, 0)) (j := 0) (by simp [batchOf, one]) (by simp [batchOf, one])
          keptLaid_new
      have three := three_iff (E := E) ExactSeeds.Proof.marks req wired
      have out := output_single (E := E) h1 h2 small req some' wired (en ▸ join_range k0 (mem_many hf 0 F.attempts.2.2))
        fun y hy => (gate named range kp f m ω ζ y hy).2
      rw [en] at three out
      by_cases d : LowClear H Γ.σ a.2 s (E.mu x.msg) (join (kp 0) (f 0))
      · rw [if_neg fun b : Early H C 2 s x w => three.1 b d, if_pos d, out]; rfl
      · rw [if_pos (show Early H C 2 s x w from three.2 d), if_neg d, show w.kept (0, 0) = kp 0 from rfl, if_pos k0]
    rw [go_eq]
    simp only [law_bind, mean_bind, law_pure, mean_pure]
    refine le_of_eq ((mean_congr _ fun kp hk => mean_congr _ fun f hf => (mean_congr _ fun m _ => (mean_congr _ fun ω _ =>
      (mean_congr _ fun ζ _ => key kp hk f hf m ω ζ).trans (mean_const ..)).trans (mean_const ..)).trans (mean_const ..)).trans ?_)
    let g (k : Vec 3 ℤ) (f : Vec 2 ℤ) := if LowClear H Γ.σ a.2 s (E.mu x.msg) (join k f) then φ (c (join k f))
      else if gives then mean (nonce 2) fun f => φ (c (join k f)) else φ none
    refine ((mean_congr _ fun kp _ => mean_many_head (nonce 2) 0 F.attempts.2.2 (g (kp 0))).trans
      (mean_many_head (nonce 3) 0 F.attempts.2.1 fun k => mean (nonce 2) (g k))).trans ?_
    by_cases t : gives
    · rw [if_pos t, carried_eq]
      simp only [mean_bind]
      refine mean_congr _ fun k hk => mean_congr _ fun f hf => Eq.symm ((mean_congr _ fun m _ => ?_).trans (mean_const ..))
      have b (p) : 0 ≤ ((m p).val : ℤ) + (0 : Vec 6 ℤ) p ∧ ((m p).val : ℤ) + (0 : Vec 6 ℤ) p ≤ (Γ.setting.B : ℕ) :=
        gate_range (fun _ => ⟨le_rfl, by simp⟩) m p
      by_cases d : LowClear H Γ.σ a.2 s (E.mu x.msg) (join k f)
      · simp only [g, if_pos d, honest_capped h1 h2 (join_range hk hf) b, law_pure, mean_pure, mean_const]
        rfl
      · simp only [g, if_neg d, if_pos t]
        exact mean_congr _ fun f' hf' => by rw [honest_capped h1 h2 (join_range hk hf') b, law_pure, mean_pure]
    · rw [if_neg t, cappedPass_eq, law_sample_seq, mean_bind, mean_nonce_join]
      refine mean_congr _ fun k hk => mean_congr _ fun f hf => ?_
      rw [law_pure, mean_pure]
      by_cases d : LowClear H Γ.σ a.2 s (E.mu x.msg) (join k f)
      · exact if_pos d
      · simp only [g, if_neg d, if_neg t, capped_marked h1 h2 (join_range hk hf) d]
end ExactSeeds.Joined.Proof.Carry
