import ExactSeeds.Robust.Witness.ProgressControlManyPaths
import ExactSeeds.Robust.Witness.ProgressControlManyViews
/-! # A program for all holders that leads the coordinator to Release and stops there -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Many
open Classical Finset Function Common Engine
open Proof.Progress (Rel Path rel_bind path_bind path_map path_call path_pure)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {H : Bytes → Out} {E : Rho → Mat} {T : Tab (Hash.Ans (G := G))} {j₀ : G.H}
variable (ρ) in
/-- What all faulty holders send in round `k` under the digest `g`: the entry zero in the rounds of a reveal, nothing at Release, and else one fixed
message with a commitment to the entry zero. -/
def speak (k : ℕ) (g : G.Dg) : Prog G.Hash Hash.Ans (G.H → G.Answer ρ) :=
  if k = 5 ∨ k = 8 then pure fun _ => .revealed (0, Classical.arbitrary _) else if k = 9 then pure fun _ => .refused else
    (fun d j => .sent (plain G) (some (d j))) <$> each Γ.N fun j => (call (R := Hash.Ans) (.tally (.commit g j 0 (Classical.arbitrary _))) : Prog _ _ G.Dg)
variable (ρ) in
/-- Faulty holders that follow the digests of batches and of the chain, by the requests to the holder `j₀`, and speak in each round of a run. -/
def stallers (j₀ : G.H) : G.Cheaters ρ where
  σ := (ℕ → Option G.Dg) × ℕ × G.Dg
  start := (fun _ => none, 0, Classical.arbitrary _)
  act q s := match q.1 j₀ with
    | some (.offer y) => match q.2 j₀ with
      | .digest d => pure (fun _ => .refused, update s.1 y.b (some d), s.2)
      | _ => pure (fun _ => .refused, s)
    | some (.start _ r l) => do
      let g : G.Dg ← call (R := Hash.Ans) (.name (Mem.naming { Mem.start G ρ with digest := s.1 } r l))
      (·, s.1, 0, g) <$> speak ρ 0 g
    | some (.reply _ _ _ e _ _) => do
      let y : G.Dg × G.Coins ← call (R := Hash.Ans) (.chain (s.2.1 + 1) s.2.2 e)
      (·, s.1, s.2.1 + 1, y.1) <$> speak ρ (s.2.1 + 1) y.1
    | _ => pure (fun _ => .refused, s)
/-- The answers in round `k`. -/
structure Spoke (T : Tab (Hash.Ans (G := G))) (k : ℕ) (g : G.Dg) (o : G.H → G.Answer ρ) : Prop where
  reveal : k = 5 ∨ k = 8 → o = fun _ => .revealed (0, Classical.arbitrary _)
  silent : k = 9 → o = fun _ => .refused
  sent : ¬ (k = 5 ∨ k = 8) → k ≠ 9 → ∃ d : G.H → G.Dg, o = (fun j => .sent (plain G) (some (d j))) ∧
    ∀ j, T (.tally (.commit g j 0 (Classical.arbitrary _))) = some (d j)
theorem spoke {k g} {o : G.H → G.Answer ρ} (h : Path T (speak ρ k g) o) : Spoke T k g o := by
  unfold speak at h
  refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
  · rwa [if_pos a] at h
  · rwa [if_neg (by omega), if_pos a] at h
  · rw [if_neg a, if_neg b] at h
    obtain ⟨d, h, e⟩ := path_map.1 h
    exact ⟨d, e, fun j => path_call.1 (path_each h j)⟩

section Calls
variable {A : G.Cheaters ρ} {s s' : A.σ}
theorem rel_hashes {z : G.Hash} {y : z.Ans} (r : Rel (hears H E A T) (hashes H E z) s y s') : T z = some y ∧ s' = s := rel_call.1 r
theorem rel_tell {x y} (r : Rel (hears H E A T) (Engine.tell H E x) s y s') : ∃ o, Path T (A.act (fun _ => some x, fun _ => y) s) (o, s') := by
  obtain ⟨y', s₁, r₁, r⟩ := rel_bind.1 r
  obtain ⟨o, s₂, r₂, rfl, rfl⟩ := rel_bind.1 r
  obtain rfl : s₁ = s := rel_call.1 r₁
  exact ⟨o, rel_call.1 r₂⟩
theorem rel_toAll (all : G.corrupt = univ) {S x o} (hS : S = univ) (r : Rel (hears H E A T) (toAll H E S x) s o s') :
    ∃ o₀, Path T (A.act (fun j => some (x j), o₀) s) (o, s') := by
  subst hS
  obtain ⟨o₀, s₁, r₁, r⟩ := rel_bind.1 r
  obtain ⟨o₁, s₂, r₂, e, rfl⟩ := rel_bind.1 r
  obtain ⟨rfl, -⟩ := rel_each (K := fun _ _ => True) (fun j y s' h => by
    rw [if_neg (by simp [all])] at h
    exact ⟨h.2, trivial⟩) r₁
  obtain rfl : o = o₁ := e.trans (funext fun j => if_pos (all ▸ mem_univ j))
  have : Path T (A.act (fun j => if j ∈ univ then some (x j) else none, o₀) s₁) (o, s') := rel_call.1 r₂
  exact ⟨o₀, by simpa using this⟩
theorem rel_challenges {pk : Online.Key} {r : Request Γ} {v ch}
    (h : Rel (hears H E A T) (challenges (fun x => pure (H x)) pk r v) s ch s') : s' = s ∧ ∀ a k, |scale (ch a).2 (low pk.2) k| ≤ 200704 := by
  have zero (k) : |scale (0 : Chal) (low pk.2) k| ≤ 200704 := by simp [scale, ringMul]
  unfold challenges at h
  split at h
  · obtain ⟨mu, s₁, ⟨-, e₁⟩, h₁⟩ := rel_bind.1 h
    obtain ⟨c, h₂, rfl⟩ := rel_map.1 h₁
    obtain ⟨e, b⟩ := rel_each (K := fun _ (y : Bytes × Chal) => ∀ k, |scale y.2 (low pk.2) k| ≤ 200704) (by
      intro i y s' q
      simp only [challengeOf, pure_bind, rel_pure] at q
      refine ⟨q.2, fun k => ?_⟩
      rw [q.1]
      dsimp only
      exact Regularity.abs_scale_low _ _ k) h₂
    refine ⟨e.trans e₁, fun a k => ?_⟩
    dsimp only
    split_ifs
    exacts [b _ k, zero k]
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ => zero⟩
end Calls

variable (V : Γ.Valid) (most : 0 < G.most) (all : G.corrupt = univ) {pk : Online.Key} {P : Finset G.H} (hP : P.Nonempty)
include V most all hP
theorem rounds_fail {r : Request Γ} (W : Whole r) (msg : Bytes) : ∀ (left : ℕ) (m : G.Mem ρ) (u : G.Sight) (o h) (s s' : (stallers ρ j₀).σ) (y),
    9 < left + u.round → Stage pk.2 r u → s.2 = (u.round, u.g) → Spoke T u.round u.g o →
    (u.round = 5 ∨ u.round = 8 → ∀ j, ∃ d, T (.tally (.commit u.prev j 0 (Classical.arbitrary _))) = some d ∧ h.2 j = some d) →
    Rel (hears H E (stallers ρ j₀) T) (rounds H E pk P msg left m u o h) s y s' → ∃ b, y.1 = some (.failed, b)
  | 0, _, _, _, _, _, _, _, l, S, _, _, _, _ => absurd S.round (by omega)
  | left + 1, m, u, o, h, s, s', y, l, S, hs, sp, hh, R => by
    have st := S.step V W
    have onl := S.online W
    have onw (k : u.round < 9) (m' : G.Mem ρ) (e root list) (h' : Option G.Test × (G.H → Option G.Dg)) (he : e = reply pk P u)
        (hh' : u.round + 1 = 5 ∨ u.round + 1 = 8 → ∀ j, ∃ d, T (.tally (.commit u.g j 0 (Classical.arbitrary _))) = some d ∧ h'.2 j = some d)
        (R : Rel (hears H E (stallers ρ j₀) T) (show G.Chair ρ H E (Option (Fate × G.Blame) × G.Mem ρ × G.Sight) from do
          let o ← Engine.toAll H E u.O fun j => .reply j u.au ((m'.tasks u.au j).length - 1) e root list
          let ch : ℕ → Bytes × Chal ← match u.task with
            | .run r _ => challenges (fun x => pure (H x)) pk r (u.view ++ [u.said pk.2 e])
            | .audit _ => pure fun _ => ([], 0)
          let v := u.next pk.2 e ch (← hashes H E (.chain (u.round + 1) u.g e))
          if v.step pk.2 = .stop then pure (none, m', v) else rounds H E pk P msg left m' v o h') s y s') : ∃ b, y.1 = some (.failed, b) := by
      obtain ⟨o', s₁, r₁, R⟩ := rel_bind.1 R
      obtain ⟨o₀, p⟩ := rel_toAll all onl r₁
      obtain ⟨z, p₁, p⟩ := path_bind.1 p
      obtain ⟨o'', p₂, e'⟩ := path_map.1 p
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      have p₁ := path_call.1 p₁
      rw [hs] at p₁ p₂
      obtain ⟨lay, task⟩ := S.task
      rw [task] at R
      obtain ⟨ch, s₂, r₂, R⟩ := rel_bind.1 R
      obtain ⟨rfl, mild⟩ := rel_challenges r₂
      obtain ⟨z', s₃, r₃, R⟩ := rel_bind.1 R
      obtain ⟨q, rfl⟩ := rel_hashes r₃
      obtain rfl : z = z' := Option.some.inj (p₁.symm.trans q)
      subst he
      have S' := S.next V W most hP k mild z
      have no : (u.next pk.2 (reply pk P u) ch z).step pk.2 ≠ .stop := by
        rw [S'.step V W]
        unfold stepAt
        split <;> simp
      dsimp only at R
      rw [if_neg no] at R
      exact rounds_fail W msg left m' _ o' h' _ s' y (by show 9 < left + (u.round + 1); omega) S' (by rw [hs]; rfl) (spoke p₂) hh' R
    unfold rounds at R
    dsimp only at R
    by_cases rv : u.round = 5 ∨ u.round = 8
    · have : u.Reveals pk.2 := by
        unfold Sight.Reveals
        rw [st]
        rcases rv with k | k <;> rw [k] <;> exact ⟨_, _, _, rfl⟩
      rw [if_pos this, sp.reveal rv] at R
      obtain ⟨leaf, s₁, r₁, R₁⟩ := rel_bind.1 R
      obtain ⟨e₁, lf⟩ := rel_each (K := fun j y => y = h.2 j) (fun j y s' q => by
        obtain ⟨d, q₁, e⟩ := rel_map.1 q
        obtain ⟨q₂, e'⟩ := rel_hashes q₁
        obtain ⟨d', a, b⟩ := hh rv j
        exact ⟨e', e.trans ((q₂.symm.trans a).trans b.symm)⟩) r₁
      rw [e₁, if_neg (by simp [lf]), if_pos (by simp)] at R₁
      exact onw (by omega) _ _ _ _ _ (if_pos rv).symm (by omega) R₁
    · have : ¬ u.Reveals pk.2 := by
        rintro ⟨k, a, g, e⟩
        rw [st] at e
        unfold stepAt at e
        split at e <;> first | omega | cases e
      rw [if_neg this] at R
      by_cases nine : u.round = 9
      · rw [st, nine, sp.silent nine] at R
        obtain ⟨x, R₁, ey⟩ := rel_map.1 R
        unfold release at R₁
        dsimp only [Option.map_none] at R₁
        have no (Q : Finset G.H) (a b : Prop) : ¬ (a ∧ #Q = Γ.f + 1 ∧ (∀ j ∈ Q, (none : Option G.Packet) ≠ none) ∧ b) := fun ⟨_, c, n, _⟩ =>
          let ⟨j, hj⟩ := card_pos.1 (c ▸ Nat.succ_pos _); n j hj rfl
        rw [if_neg (no _ _ _)] at R₁
        obtain ⟨b, s₁, -, ex, -⟩ := rel_bind.1 R₁
        rw [if_neg fun ⟨Q, h⟩ => no _ _ _ h] at ex
        exact ⟨_, by rw [ey, ex]⟩
      · obtain ⟨d, rfl, hd⟩ := sp.sent rv nine
        have k : u.round < 9 := by have := S.round; omega
        split at R
        · rename_i a e
          rw [st] at e
          generalize u.round = n at k e
          interval_cases n <;> cases e
        rw [if_neg (by simp)] at R
        by_cases c : u.check pk.2 = none
        · rw [if_pos c] at R
          exact onw k _ _ _ _ _ (by simp [reply, rv]) (fun _ j => ⟨d j, hd j, by simp [onl]⟩) R
        · rw [if_neg c] at R
          obtain ⟨root, s₁, r₁, R₁⟩ := rel_bind.1 R
          obtain ⟨g, r₂, e⟩ := rel_map.1 r₁
          rw [(rel_hashes r₂).2] at R₁
          exact onw k _ _ _ _ _ (by simp [reply, rv]) (fun _ j => ⟨d j, hd j, by simp [onl]⟩) R₁

omit V most hP in
theorem batch_digest {m m' : G.Mem ρ} {x q z named} {s s' : (stallers ρ j₀).σ} (hq : q.prep = univ) (hs : s.1 = m.digest)
    (R : Rel (hears H E (stallers ρ j₀) T) (Engine.batch H E m x q z named) s m' s') : s'.1 = m'.digest := by
  unfold Engine.batch at R
  obtain ⟨_, s₁, r₁, R₁⟩ := rel_bind.1 R
  obtain ⟨_, s₂, r₂, R₂⟩ := rel_bind.1 R₁
  obtain ⟨y, s₃, r₃, R₃⟩ := rel_bind.1 R₂
  obtain ⟨_, p₁⟩ := rel_tell r₁
  obtain ⟨_, p₂⟩ := rel_toAll all hq r₂
  obtain ⟨_, p₃⟩ := rel_tell r₃
  have e₁ : s₁ = s := (Prod.mk.inj p₁).2
  have e₂ : s₂ = s₁ := (Prod.mk.inj p₂).2
  cases y
  case digest g =>
    obtain ⟨_, s₄, r₄, R₄⟩ := rel_bind.1 R₃
    obtain ⟨_, s₅, r₅, e, e'⟩ := rel_bind.1 R₄
    obtain ⟨_, p₄⟩ := rel_tell r₄
    obtain ⟨_, p₅⟩ := rel_toAll all hq r₅
    rw [e, e', (Prod.mk.inj p₅).2, (Prod.mk.inj p₄).2, (Prod.mk.inj p₃).2, e₂, e₁]
    exact congrArg (update · _ _) hs
  all_goals
    rw [R₃.1, R₃.2, (Prod.mk.inj p₃).2, e₂, e₁, hs]
omit hP in
theorem serve_fails {m : G.Mem ρ} {x : G.Job ρ} {s s' : (stallers ρ j₀).σ} {y} (hO : x.O = univ) (hs : s.1 = m.digest)
    (R : Rel (hears H E (stallers ρ j₀) T) (Engine.serve H E pk m x) s y s') : y.1.fate = .failed := by
  unfold Engine.serve at R
  obtain ⟨_, s₁, r₁, R₁⟩ := rel_bind.1 R
  obtain ⟨m₂, s₂, r₂, R₂⟩ := rel_bind.1 R₁
  obtain ⟨m₃, s₃, r₃, R₃⟩ := rel_bind.1 R₂
  obtain ⟨o, s₄, r₄, R₄⟩ := rel_bind.1 R₃
  obtain ⟨g, s₅, r₅, R₅⟩ := rel_bind.1 R₄
  obtain ⟨⟨z, m₆, v⟩, s₆, r₆, R₆⟩ := rel_bind.1 R₅
  obtain ⟨_, s₇, -, R₇⟩ := rel_bind.1 R₆
  obtain ⟨_, p₁⟩ := rel_toAll all hO r₁
  have d₃ := batch_digest all hO (batch_digest all hO (((congrArg (·.1) (Prod.mk.inj p₁).2)).trans hs) r₂) r₃
  obtain ⟨_, p₄⟩ := rel_toAll all hO r₄
  obtain ⟨g', a, p⟩ := path_bind.1 p₄
  obtain ⟨o', b, e⟩ := path_map.1 p
  obtain ⟨c, e₅⟩ := rel_hashes r₅
  have a' := path_call.1 a
  rw [d₃] at a'
  obtain rfl : g' = g := Option.some.inj (a'.symm.trans c)
  obtain ⟨rfl, e₄⟩ := Prod.mk.inj e
  have hP : (x.O.toList.take (Γ.f + 1)).toFinset.Nonempty := by
    rw [List.toFinset_nonempty_iff, Ne, List.take_eq_nil_iff, hO, toList_eq_nil]
    exact fun h => h.elim (Nat.succ_ne_zero _) (ne_empty_of_mem (mem_univ j₀))
  obtain ⟨b, e⟩ := rounds_fail V most all hP ⟨hO, rfl, rfl, rfl⟩ _ _ _ _ _ _ _ _ _ (by omega)
    ⟨⟨_, rfl⟩, Nat.zero_le _, ⟨0, 0, 0, rfl⟩, fun a k => (by simp [Sight.hints, Mem.first, scale, ringMul])⟩ (by rw [e₅, e₄]; rfl) (spoke b)
    (by rintro (h | h) <;> cases h) r₆
  obtain rfl : z = _ := e
  exact congrArg (·.1.fate) R₇.1
omit hP in
theorem chair_fails {known key} {next : List G.Report → G.Job ρ} {s' l} (hO : (next []).O = univ)
    (R : Rel (hears H E (stallers ρ j₀) T) (chair H E pk known key next 1) (stallers ρ j₀).start l s') : ∃ x, l = [x] ∧ x.fate = .failed := by
  obtain ⟨_, s₁, r₁, R₁⟩ := rel_bind.1 R
  obtain ⟨_, p₁⟩ := rel_tell r₁
  obtain ⟨z, R₂, rfl⟩ := rel_map.1 R₁
  obtain ⟨z', s₂, R₃, e, -⟩ := rel_bind.1 R₂
  obtain ⟨y, R₄, e'⟩ := rel_map.1 R₃
  exact ⟨y.1, by rw [e, e']; rfl, serve_fails V most all hO (congrArg (·.1) (Prod.mk.inj p₁).2) R₄⟩
end ExactSeeds.Robust.Witness.Many
