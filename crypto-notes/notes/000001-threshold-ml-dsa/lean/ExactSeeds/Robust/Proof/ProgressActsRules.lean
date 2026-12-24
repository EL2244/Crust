import ExactSeeds.Robust.Proof.ProgressActsSpeak
import ExactSeeds.Robust.Proof.StepReplyFold
import ExactSeeds.Robust.Proof.StepStartRules
/-! Progress: the replies of a round to the rules on items and runs. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Setup.Taking
open Protocol (topsIn)
variable {Y : Scene} {m m' : Y.X.Mem} {st st' : Y.X.St} {tl tl' : Y.G.tallies.State} {u v : Y.G.Sight} {e : Y.G.Msg}
  {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ} {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
  {o : List (List Name)}
variable {l : List Reply} {b : Reply}
theorem rule_reply (run : (st.party j).runs[n]? = some ⟨r, l, true⟩) :
    (side Y).rules (.reply j n b) (st, tl) = pure (.done, { moveTo st j n r l b with
      given := if Sent Y.X.C (moveTo st j n r l b) r [] then givenAt st r l b else st.given }, tl) := by
  change (fun r => (r.1, r.2, tl)) <$> memory (G := Y.G) Y.ρ Y.cap (fun y => pure (Y.H y)) Y.a Y.s (.reply j n b) st = _
  simp only [memory, run, challenges_eq _ (H := Y.H) (fun _ => rfl), pure_bind]
  split
  · rename_i a h
    have h : stepOf r (l ++ [b]) = .release a := h
    simp only [givenAt, h]; rfl
  · rename_i h1
    have : givenAt st r l b = st.given := by
      unfold givenAt
      cases h : stepOf r (l ++ [b]) <;> first | rfl | exact (h1 _ h).elim
    rw [this, ite_self]; rfl
/-- What one reply changes. -/
structure Moves (st st' : Y.X.St) (j : Y.G.H) (n : ℕ) (r : Request Y.Γ) (l : List Reply) (b : Reply) (live : Bool) : Prop where
  runs : (st'.party j).runs = (st.party j).runs.set n ⟨r, l ++ [b], live⟩
  live : live ↔ OnAfter (stepOf r (l ++ [b]))
  audits : (st'.party j).audits = (st.party j).audits
  values : st'.values = st.values
  given : Sent Y.X.C st r [] → Sent Y.X.C st' r [] ∧ givenAt st r l b ⊆ st'.given
  refused : (st'.party j).refused = refusals r (hintOf Y.H Y.X.pk r (l ++ [b]).head?) l b ++ (st.party j).refused
theorem rule_one (run : (st.party j).runs[n]? = some ⟨r, l, true⟩) (b : Reply) :
    ∃ st' live, (side Y).rules (.reply j n b) (st, tl) = pure (.done, st', tl) ∧ Moves st st' j n r l b live := by
  obtain ⟨live, hb, ru⟩ := act_live (n := n) (r := r) (w := l ++ [b]) (st.party j) (stepOf r (l ++ [b]))
  have ru' : ((moveTo st j n r l b).party j).runs = (st.party j).runs.set n ⟨r, l ++ [b], live⟩ := by
    simp only [moveTo, put, update_self]; exact ru
  refine ⟨_, live, rule_reply run, ru', hb, ?_, rfl, fun s => ?_, ?_⟩
  · simp only [moveTo, put, update_self]; exact act_audits ..
  · have s' : Sent Y.X.C (moveTo st j n r l b) r [] := fun i hi hc => by
      by_cases e : i = j
      · subst e
        exact ⟨⟨r, l ++ [b], live⟩, ru' ▸ List.mem_set (List.getElem?_eq_some_iff.1 run).1 _, rfl, List.nil_prefix⟩
      · obtain ⟨y, hy, k, -⟩ := s i hi hc
        exact ⟨y, by simpa only [moveTo, put, update_of_ne e] using hy, k, List.nil_prefix⟩
    exact ⟨s', by simp only [if_pos s']; exact List.Subset.refl _⟩
  · simp only [moveTo, put, update_self, replyAt, act_refused]; rfl
theorem grown_next (G : Y.X.Grown u) (t : Y.X.Takes u e y) : Y.X.Grown (Y.X.next u e y) :=
  let ⟨u₀, f, a⟩ := G; ⟨u₀, f, a.tail ⟨e, y, t, rfl⟩⟩
/-- The pair that a release gives, on the view that enters it. -/
theorem given_pair (G : Y.X.Grown v) (key : v.key = .inl r) (vw : v.view = l ++ [b]) {a} (s : v.step Y.X.t = .release a) :
    (r.msg, assemble Y.X.A Y.X.t (v.seen a).tops (v.seen a).ct (v.seen a).c
      (modq (st.values.nonce (r.name a)) + scale (v.seen a).c (modq Y.s.1))) ∈ givenAt st r l b := by
  have q : stepOf r (l ++ [b]) = .release a := vw ▸ (G.step key).symm.trans s
  have ch := G.chal key a
  obtain ⟨w₁, l', rfl⟩ : ∃ w₁ l', l = .tops w₁ :: l' := by
    rcases l with _ | ⟨x, l⟩
    · cases b <;> cases q
    · cases x
      case tops => exact ⟨_, _, rfl⟩
      all_goals cases q
  have tp := G.tops (au_false key) (w := w₁) (by rw [vw]; rfl) a
  rw [vw] at ch
  simp only [givenAt, q, releaseOf, ← ch, ← tp]
  exact List.mem_cons_self
/-- The replies of a round. -/
theorem rule_fold (G : Y.X.Grown u) (key : u.key = .inl r) (t : Y.X.Takes u e y) (old : (st.party j).runs[n]? = some ⟨r, u.view, true⟩) :
    ∃ last st', ∃ live : Bool,
      (u.replies Y.X.t e (Y.X.ch u e)).foldlM (fun s z => (side Y).rules (.reply j n z) s.2) (.done, st, tl) = pure (last, st', tl) ∧
      (st'.party j).runs = (st.party j).runs.set n ⟨r, (Y.X.next u e y).view, live⟩ ∧ (live ↔ (Y.X.next u e y).Goes Y.X.t) ∧
      (st'.party j).audits = (st.party j).audits ∧
      (∀ a, (Y.X.next u e y).step Y.X.t = .release a → Sent Y.X.C st r [] → (r.msg, assemble Y.X.A Y.X.t ((Y.X.next u e y).seen a).tops
        ((Y.X.next u e y).seen a).ct ((Y.X.next u e y).seen a).c
          (modq (st.values.nonce (r.name a)) + scale ((Y.X.next u e y).seen a).c (modq Y.s.1))) ∈ st'.given) ∧
      ∀ a < r.attempts.length, u.Ends Y.X.t → r.Refuses ((Y.X.next u e y).hints Y.X.t) u.view (u.said Y.X.t e) a →
        (⟨r, u.view ++ [u.said Y.X.t e], a⟩ : Refusal Y.Γ) ∈ (st'.party j).refused := by
  have G' := grown_next G t
  have key' : (Y.X.next u e y).key = .inl r := (after_key (.single ⟨e, y, t, rfl⟩)).1.trans key
  have next : (Y.X.next u e y).Goes Y.X.t ↔ OnAfter (stepOf r (Y.X.next u e y).view) := by
    unfold Sight.Goes; rw [G'.step key']; rfl
  have hint {k} (vw : (Y.X.next u e y).view = u.view ++ [u.said Y.X.t e] ++ k) :
      (Y.X.next u e y).hints Y.X.t = hintOf Y.H Y.X.pk r (u.view ++ [u.said Y.X.t e]).head? := by
    funext a
    rw [Sight.hints, show ((Y.X.next u e y).seen a).c = _ from congrArg Prod.snd (G'.chal key' a), vw, hintOf]
    cases u.view <;> rfl
  rcases replies_cases (e := e) key with ⟨q, ne⟩ | ⟨b, q⟩ | ⟨q, a, g, k⟩
  · have vw : (Y.X.next u e y).view = u.view := by rw [next_view, q, List.append_nil]
    have sp : (Y.X.next u e y).step Y.X.t = u.step Y.X.t := by rw [G'.step key', G.step key, vw]
    refine ⟨.done, st, true, by rw [q]; rfl, ?_, by simpa only [Sight.Goes, sp, true_iff] using t.1, rfl,
      fun a k => (t.1.2 a (sp ▸ k)).elim, fun _ _ d => (ne d).elim⟩
    obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 old
    rw [vw, ← e, List.set_getElem_self]
  · have vw : (Y.X.next u e y).view = u.view ++ [b] := by rw [next_view, q]
    obtain ⟨s₁, live, e₁, M⟩ := rule_one (tl := tl) old b
    refine ⟨.done, s₁, live, by simp only [q, List.foldlM_cons, List.foldlM_nil, e₁, pure_bind], vw ▸ M.runs, by rw [next, vw, M.live],
      M.audits, fun a k s => (M.given s).2 (given_pair G' key' vw k), fun a l d f => ?_⟩
    obtain rfl : u.said Y.X.t e = b := by
      rw [Sight.replies, if_pos d] at q
      exact (List.cons.inj q).1
    rw [hint (k := []) (by simpa using vw)] at f
    exact M.refused ▸ List.mem_append_left _ (mem_refusals.2 ⟨rfl, rfl, l, f⟩)
  · have vw : (Y.X.next u e y).view = u.view ++ [u.said Y.X.t e] ++ [.tick] := by rw [next_view, q]; simp
    obtain ⟨s₁, live, e₁, M⟩ := rule_one (tl := tl) old (u.said Y.X.t e)
    obtain rfl := M.live.2 (by simp [OnAfter, k])
    have new : (s₁.party j).runs[n]? = some ⟨r, u.view ++ [u.said Y.X.t e], true⟩ := by
      rw [M.runs, List.getElem?_set_self (List.getElem?_eq_some_iff.1 old).1]
    obtain ⟨s₂, live, e₂, M'⟩ := rule_one (tl := tl) new .tick
    refine ⟨.done, s₂, live, by simp only [q, List.foldlM_cons, List.foldlM_nil, e₁, e₂, pure_bind], by rw [M'.runs, M.runs, List.set_set, vw],
      by rw [next, vw, M'.live], M'.audits.trans M.audits, fun a k s => ?_, fun a l _ f => ?_⟩
    · exact M.values ▸ (M'.given (M.given s).1).2 (given_pair G' key' vw k)
    · rw [hint vw] at f
      rw [M'.refused, M.refused]
      exact List.mem_append_right _ (List.mem_append_left _ (mem_refusals.2 ⟨rfl, rfl, l, f⟩))
end ExactSeeds.Robust.Proof.Progress
