import LargeTables.Proof.Honest.Stages
import Common.Tools.OracleTable

/-! # An honest batch: one call for each holder -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
open scoped ENNReal
namespace Setting
variable {G : Setting}
section All
variable {S β : Type} [Inhabited β] {h : (c : G.Call) → S → PMF (Call.Ans G c × S)} {f : G.H → Prog G.Call (Call.Ans G) β}
theorem all_inv {Q : S → Prop} {pre : G.H → S → Prop} {post : G.H → β → S → Prop}
    (step : ∀ j s, Q s → pre j s → ∀ r ∈ (lawWith h (f j) s).support, Q r.2 ∧ post j r.1 r.2 ∧ ∀ l ≠ j, (pre l s → pre l r.2) ∧ ∀ b, post l b s → post l b r.2)
    {s : S} (hQ : Q s) (hp : ∀ j, pre j s) : ∀ r ∈ (lawWith h (all f) s).support, Q r.2 ∧ ∀ j, post j (r.1 j) r.2 := by
  have key (L : List G.H) (nd : L.Nodup) : ∀ (y : G.H → β) s, Q s → (∀ j ∈ L, pre j s) → (∀ j ∉ L, post j (y j) s) →
      ∀ r ∈ (lawWith h (L.foldlM (fun y j => update y j <$> f j) y) s).support, Q r.2 ∧ ∀ j, post j (r.1 j) r.2 := by
    induction L with
    | nil => intro y s q _ b r hr; obtain rfl := mem_lawWith_pure.1 hr; exact ⟨q, fun j => b j (by simp)⟩
    | cons j L ih =>
      intro y s q a b r hr
      rw [List.foldlM_cons] at hr
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨x', hx', rfl⟩ := mem_lawWith_map.1 hx
      obtain ⟨q', p', o⟩ := step j s q (a j (by simp)) x' hx'
      have nj := (List.nodup_cons.1 nd).1
      refine ih (List.nodup_cons.1 nd).2 _ _ q' (fun l hl => (o l fun e => nj (e ▸ hl)).1 (a l (by simp [hl]))) (fun l hl => ?_) r hr
      by_cases e : l = j
      · subst e; simpa using p'
      · simp only [update_of_ne e]; exact (o l e).2 _ (b l (by simp [e, hl]))
  exact key _ (nodup_toList _) _ s hQ (fun j _ => hp j) fun j hj => absurd (by simp) hj
/-- A step that may be put before the first call. -/
theorem all_first [Nonempty G.H] {s : S} (p : PMF S) (e : ∀ j ψ, mean (lawWith h (f j) s) ψ = mean p fun s' => mean (lawWith h (f j) s') ψ)
    (φ : (G.H → β) × S → ℝ≥0∞) : mean (lawWith h (all f) s) φ = mean p fun s' => mean (lawWith h (all f) s') φ := by
  unfold all
  rcases e' : (univ : Finset G.H).toList with _ | ⟨j, L⟩
  · exact absurd (toList_eq_nil.1 e') univ_nonempty.ne_empty
  · simp only [List.foldlM_cons, mean_lawWith_seq, mean_lawWith_map]; exact e j _
end All

variable (C' : Finset G.H) (X : G.Profile)
abbrev State (G : Setting) := G.Real × Tab (Hash.Ans G)
abbrev host : (c : G.Call) → G.State → PMF (Call.Ans G c × G.State) := under (ro (Hash.law G)) (engine ∅ C' X)
variable {C' X}
/-- The message and the run after a reply. -/
def Live.after (L : G.Live) (t : G.Table) (j : G.H) : Option G.Live → G.Sent × G.Run
  | none => (.stop, .stopped L)
  | some L' => if L'.taken = L.levels + 4 then (.stop, .passed L') else (L'.message t j, .live L')
theorem host_reply {s : G.State} {j : G.H} {n : ℕ} {L : G.Live} (hL : s.1.parties.runs j n = .live L) (e : G.Reply) :
    ∃ mem : Option G.Live → G.H → G.Dg → G.Outs, ∀ T, host C' X (.reply j n e) (s.1, T) =
      (lawWith (ro (Hash.law G)) (L.take (s.1.parties.table ∅ C' L.prog) j e) T).map fun p => let o := L.after (s.1.parties.table ∅ C' L.prog) j p.1
        (o.1, { s.1 with parties := { s.1.parties with runs := put s.1.parties.runs j n o.2 }, memory := mem p.1 }, p.2) := by
  refine ⟨fun p => match (Run.live L : G.Run), Parties.result ∅ C'
      { s.1.parties with runs := put s.1.parties.runs j n (L.after (s.1.parties.table ∅ C' L.prog) j p).2 } j n with
    | .live _, some r => update s.1.memory j (update (s.1.memory j) r.1 r.2)
    | _, _ => s.1.memory, fun T => ?_⟩
  simp only [host, under, engine, Parties.reply, hL, Live.step, lawWith_map, PMF.map_comp]
  rfl
theorem put_self {β : Type} (s : G.H → ℕ → β) (i n b) : put s i n b i n = b := by simp [put]
theorem put_ne {β : Type} (s : G.H → ℕ → β) {i l : G.H} (h : l ≠ i) (n b m) : put s i n b l m = s l m := by simp [put, h]

namespace Fixed
variable {F : G.Fixed} {M : G.Moving}
/-- All runs are live in the state M. -/
def At (C' : Finset G.H) (F : G.Fixed) (M : G.Moving) (s : G.Real) : Prop := s.parties.table ∅ C' F.P = F.t ∧ ∀ j, s.parties.runs j 1 = .live (F.live M j)
/-- One round of replies. -/
abbrev round (F : G.Fixed) (M : G.Moving) := all fun j => call (R := Call.Ans G) (Call.reply j 1 (F.reply M j))
theorem round_support {s : G.State} (hs : At C' F M s.1) {N : G.H → G.Live → Prop}
    (hT : ∀ j, ∀ p ∈ (lawWith (ro (Hash.law G)) (F.take M j) s.2).support, p.2 = s.2 ∧ ∃ L, p.1 = some L ∧ N j L) :
    ∀ r ∈ (lawWith (host C' X) (F.round M) s).support, (r.2.2 = s.2 ∧ r.2.1.parties.table ∅ C' F.P = F.t) ∧
      ∀ j, ∃ L, N j L ∧ (r.1 j, r.2.1.parties.runs j 1) = (F.live M j).after F.t j (some L) := by
  refine all_inv (Q := fun u : G.State => u.2 = s.2 ∧ u.1.parties.table ∅ C' F.P = F.t) (pre := fun j (u : G.State) => u.1.parties.runs j 1 = .live (F.live M j))
    (post := fun j b (u : G.State) => ∃ L, N j L ∧ (b, u.1.parties.runs j 1) = (F.live M j).after F.t j (some L)) ?_ ⟨rfl, hs.1⟩ hs.2
  intro j u q a r hr
  obtain ⟨mem, e⟩ := host_reply (C' := C') (X := X) a (F.reply M j)
  rw [lawWith_call, show u = (u.1, u.2) from rfl, e, PMF.mem_support_map_iff] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  have t : u.1.parties.table ∅ C' (F.live M j).prog = F.t := q.2
  rw [t, q.1] at hp
  obtain ⟨e1, L, e2, hN⟩ := hT j p hp
  refine ⟨⟨e1, q.2⟩, ⟨L, hN, by simp only [put_self, t, e2]⟩, fun l hl => ?_⟩
  simp only [put_ne _ hl]
  exact ⟨id, fun _ => id⟩
/-- If all parties make one call of the hash, it may be made first. -/
theorem round_first [Nonempty G.H] {s : G.State} (hs : At C' F M s.1) {z : G.Hash} {g : G.H → Hash.Ans G z → Option G.Live}
    (hT : ∀ j, F.take M j = g j <$> call z) (φ) : mean (lawWith (host C' X) (F.round M) s) φ =
      mean (ro (Hash.law G) z s.2) fun a => mean (lawWith (host C' X) (F.round M) (s.1, a.2)) φ := by
  rw [all_first ((ro (Hash.law G) z s.2).map fun a => (s.1, a.2)) ?_, mean_map]
  intro j ψ
  obtain ⟨mem, e⟩ := host_reply (C' := C') (X := X) (hs.2 j) (F.reply M j)
  have t : s.1.parties.table ∅ C' (F.live M j).prog = F.t := hs.1
  have k : (F.live M j).take F.t j (F.reply M j) = g j <$> call z := hT j
  obtain ⟨s, T⟩ := s
  simp only at e t
  simp only [lawWith_call, mean_map, e, t, k, mean_lawWith_map]
  refine mean_congr _ fun a ha => ?_
  rw [ro_some _ (v := a.1) (by rw [(mem_ro _ ha).1]; simp), mean_pure]
end Fixed
end Setting
end LargeTables
