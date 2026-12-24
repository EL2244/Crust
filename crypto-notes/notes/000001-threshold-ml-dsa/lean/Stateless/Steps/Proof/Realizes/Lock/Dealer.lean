import Stateless.Steps.Proof.Realizes.Lock.DealerParts
/-! # Two runs in step: the dealer's replies -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B64 FinalPair encodeTag)
open Stateless.Sessions (Book label)

variable {P : Setup} {X : Fix P} {s : Sess} {x : Place} {mu : Bytes} {n : ℕ} {slots : ℕ → Slots}
namespace Dealer
/-- The record of a reply of the dealer, in one game. -/
theorem Before.own {Memo τ : Type} {G : Game P Memo τ} {σ₀ σ : St P} {w : Run P Memo} {old : Msgs P}
    {inbox out : Place → Option (Payload P)} (p : Before X G σ₀ s mu n slots w old) (d : X.Drew σ₀ s mu 0 n slots w)
    (low : n ≤ s.C.E → (bodyOf (out 2)).1 = fun k i (j : Fin 256) => (halfD G.F X.A s (label mu) w 2 k i).getD j 0)
    (proof : n = s.C.E + 1 → ∃ VD ms c, σ.T (.pub (.prover 0 (w.views n) none)) = some VD ∧
      X.Proved σ (.seed s.S.E₂) (.seed s.S.E₁) (w.views 0) VD (dealerSide s true (halfD G.F X.A s (label mu) w 1))
        (dealerSide s false (halfD G.F X.A s (label mu) w 2)) ms c ∧ ∀ x ≠ 0, ∃ mac,
        out x = some (.sealed (0, ms, c, 0, 0, mac, fun k p => encodeTag (tagsFor s mu G x k p))) ∧ Macs X s mu G σ w (w.views n) x mac)
    (verdicts : n = s.C.E + 2 → ∀ x ≠ 0, ∃ h p, out (across x) = some (.sealed (0, 0, 0, h, p, 0, 0)) ∧
      Judged X s mu G σ w x (bodyOf (inbox x)) h p) :
    X.Own G σ s mu 0 n w (extend s old n 0 inbox out) where
  got e := nomatch e
  theirs e := absurd rfl e
  mine e := absurd rfl e
  shares e := absurd rfl e
  dealt _ m hm := by
    rcases (le_min_iff.1 hm).1.eq_or_lt with rfl | lt
    · rw [extend_out, shape_bits_dealer, low (le_min_iff.1 hm).2]; rfl
    · rw [extend_gave lt (by decide), p.dealt d lt (le_min_iff.1 hm).2]
  proveD _ e := by
    obtain ⟨VD, ms, c, k, pr, o⟩ := proof e
    exact ⟨VD, ms, c, k, pr, fun x hx => (o x hx).imp fun mac u => ⟨by rw [extend_out, u.1]; rfl, u.2⟩⟩
  proveE e := absurd rfl e
  verdicts _ e x hx := by
    obtain ⟨h, q, o, j⟩ := verdicts e x hx
    subst e
    rw [extend_in, extend_out, o]
    exact ⟨h, q, j.1, by simp [shape]; exact ⟨rfl, rfl, rfl⟩, j.2⟩
  checkO e := absurd rfl e
  checkD e := absurd rfl e
  told e := absurd rfl e
  fromD e := absurd rfl e
  truth e := absurd rfl e
  unmasked e := absurd rfl e

variable {D : Recs P} {z : Notes} {a : St P} {b : St P × Book} {d : Delivery P} {old old' : Msgs P} {w : Run P Unit} {w' : Run P Shown}
  {inbox inbox' : Place → Option (Payload P)}
/-- What a reply of the dealer gives, from its parts. -/
theorem spoke (h₃ : X.CarSpec) (R : X.Ready D z a b s mu 0 n slots d old old' w w' inbox inbox') {a' b' : St P}
    {out out' : Place → Option (Payload P)} (c : a'.kept.chan = a.kept.chan) (c' : b'.kept.chan = b.1.kept.chan)
    (sealed : Fix.Sealed s 0 n inbox inbox') (none' : ∀ x, ¬ s.Due n 0 x → out x = none ∧ out' x = none)
    (some' : ∀ x, s.Due n 0 x → ∃ m m', out x = some (.sealed m) ∧ out' x = some (.sealed m') ∧
      X.Alike s n 0 x (shape s n 0 x m) (shape s n 0 x m'))
    (oA : X.Own X.one a' s mu 0 n w (extend s old n 0 inbox out)) (oB : X.Own X.two b' s mu 0 n w' (extend s old' n 0 inbox' out')) :
    X.Spoke a a' b.1 b' s mu 0 n old old' w w' inbox inbox' (.only out, w) (.only out', w') where
  frameA := ⟨rfl, rfl, rfl, c⟩
  frameB := ⟨rfl, rfl, rfl, c'⟩
  sealed := sealed
  out x := by
    split_ifs with h
    exacts [(some' x h).imp fun _ => Exists.imp fun _ k => ⟨k.1, k.2.1⟩, none' x h]
  quiet := ⟨rfl, rfl, rfl, rfl⟩
  ownA := oA
  ownB := oB
  rel :=
    { views := R.views.symm
      took := fun m hm x h => (h₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out out' R sealed m hm x 0 (.inr rfl) h).2.2
      gave := fun m hm x h => by
        rcases hm.eq_or_lt with rfl | lt
        · obtain ⟨m, m', e, e', k⟩ := some' x h
          show X.Alike _ _ _ _ (extend s old _ 0 inbox out _ 0 x) (extend s old' _ 0 inbox' out' _ 0 x)
          rwa [extend_out, extend_out, e, e']
        · exact (h₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out out' R sealed m lt 0 x (.inl rfl) h).2.2
      checks := fun e => absurd rfl e }
theorem sealed_low (hn : n ≤ s.C.E + 1) : Fix.Sealed s 0 n inbox inbox' := fun m x e h => absurd h (not_due (by omega))

/-- The claim on one reply of the dealer. -/
def Goal (X : Fix P) (a : St P) (b : St P × Book) (s : Sess) (mu : Bytes) (n : ℕ) (old old' : Msgs P) (w : Run P Unit)
    (w' : Run P Shown) (inbox inbox' : Place → Option (Payload P)) : Prop :=
  X.SyncO (Moves (some (s.party 0, 0, w.views n)) ∅) a b (dealerRound X.one.F X.A s (label mu) n inbox w)
    (dealerRound X.two.F X.A s (label mu) n inbox' w')
    fun v v' a' b' => X.Spoke a a' b.1 b' s mu 0 n old old' w w' inbox inbox' (v, w) (v', w')

/-- Replies 0 to `E`: the dealt halves. -/
theorem deals (hX : X.Ok) (h₃ : X.CarSpec) (R : X.Ready D z a b s mu 0 n slots d old old' w w' inbox inbox') (hn : n ≤ s.C.E) :
    Goal X a b s mu n old old' w w' inbox inbox' := by
  unfold Goal dealerRound
  rw [if_pos hn, if_pos hn]
  refine .pure R.inv.twins (spoke h₃ R rfl rfl (sealed_low (by omega)) (fun x h => ?_) (fun x h => ?_)
    ((before R).1.own R.drewA (fun _ => rfl) (by omega) (by omega)) ((before R).2.own R.drewB (fun _ => rfl) (by omega) (by omega)))
  · rw [due_low hn] at h
    exact ⟨if_neg h, if_neg h⟩
  obtain rfl := (due_low hn).1 h
  refine ⟨_, _, rfl, rfl, ?_⟩
  have same (ho : s.S.E₁ ≠ X.J) : shape s n 0 2 ((fun k i (j : Fin 256) => (halfD X.one.F X.A s (label mu) w 2 k i).getD j 0, 0) : Body P) =
      shape s n 0 2 (fun k i (j : Fin 256) => (halfD X.two.F X.A s (label mu) w' 2 k i).getD j 0, 0) := by
    refine Prod.ext ?_ (by simp only [shape, Body.levels, Body.coins, Body.hash, Body.pair, Body.mac, Body.tags])
    rw [shape_bits_dealer, shape_bits_dealer]
    exact dealtAt_congr fun k i u j hj => near (x := 2) R hX (by decide) ho k i u j (by omega)
  refine ⟨by simp only [shape_coins], by simp only [shape_hash], by simp only [shape_pair],
    fun h _ _ => by rw [same h]; exact ⟨rfl, rfl, rfl⟩, fun _ _ e => by omega, fun h => same ?_⟩
  exact held_link R.started.honest h ▸ R.started.valid.1.2.2

/-- Reply `E + 1`: the proof, the MACs on masks and the tags. -/
theorem proves (hX : X.Ok) (h₁ : X.OpSpecs) (h₂ : X.ProofSpecs) (h₃ : X.CarSpec)
    (R : X.Ready D z a b s mu 0 (s.C.E + 1) slots d old old' w w' inbox inbox')
    (f : Fix.Free a (s.party 0) 0 (w.views (s.C.E + 1))) (f' : Fix.Free b.1 (s.party 0) 0 (w.views (s.C.E + 1))) :
    Goal X a b s mu (s.C.E + 1) old old' w w' inbox inbox' := by
  have v := R.started.valid
  have sm {x : Place} (hx : x ≠ 0) (ho : s.party (across x) ≠ X.J) := same R hX le_rfl hx ho
  have tops {x : Place} (hx : x ≠ 0) (ho : s.party (across x) ≠ X.J) := topsOf_congr (sm hx ho)
  have other (x : Place) (e : s.party x = X.J) : s.party (across x) ≠ X.J := e ▸ ne_across v x
  unfold Goal dealerRound
  rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_pos rfl, R.views]
  refine .lift ((calm ((h₁ a b R.inv.twins).1.ro _)).bind fun VP _ a₁ b₁ W₁ ⟨⟨rfl, eP⟩, c₁, c₁'⟩ => ?_)
  refine ((h₂ a₁ b₁ W₁.twins).proveD _ _ (.seed s.S.E₂) (.seed s.S.E₁) _ _ _ _ _ _ (free_calm f c₁) (free_calm f' c₁') eP
    (by_contra fun h => v.1.2.2 ((not_not.1 (not_or.1 h).2).trans (not_not.1 (not_or.1 h).1).symm)) (fine_dealer v _ _)
    (fine_dealer v _ _) (holds_dealer v _ _ _ _) (holds_dealer v _ _ _ _)
    (fun h => dealerSide_congr v _ (sm (x := 1) (by decide) h)) fun h => dealerSide_congr v _ (sm (x := 2) (by decide) h)).bind
    fun ⟨ms, c⟩ ⟨ms', c'⟩ a₂ b₂ W₂ ⟨ec, el, e₂, pr, pr', k₂, k₂'⟩ => ?_
  have n₂ : a₂.log.etas (w.views (s.C.E + 1)) = none := by rw [e₂, c₁.etas_eq]; exact f.etas rfl
  refine (part_sync h₁ W₂.twins _ _ ms ms' c c' fun e => ⟨n₂, tops (by decide) (other 1 e)⟩).bind
    fun _ _ a₃ b₃ W₃ ⟨t₁, t₁', o₁, o₁', m₁, m₁', u₁, e₃, k₃, k₃'⟩ => ?_
  refine (part_sync h₁ W₃.twins _ _ ms ms' c c' fun e => ⟨by rw [e₃ (other 2 e), n₂],
    tops (by decide) (other 2 e)⟩).bind fun _ _ a₄ b₄ W₄ ⟨t₂, t₂', o₂, o₂', m₂, m₂', u₂, _, k₄, k₄'⟩ => ?_
  subst o₁ o₁' o₂ o₂'
  have alike {x : Place} (hx : x ≠ 0) {t t' : P.F.E} (m : Macs X s mu X.one a₄ w (w.views (s.C.E + 1)) x t)
      (m' : Macs X s mu X.two b₄.1 w' (w.views (s.C.E + 1)) x t') (u : s.party x = X.J → t = t') :
      X.Alike s (s.C.E + 1) 0 x (shape s (s.C.E + 1) 0 x (0, ms, c, 0, 0, t, fun k p => encodeTag (tagsFor s mu X.one x k p)))
        (shape s (s.C.E + 1) 0 x (0, ms', c', 0, 0, t', fun k p => encodeTag (tagsFor s mu X.two x k p))) := by
    obtain rfl : c = c' := ec
    refine ⟨by simp only [shape_coins], by simp only [shape_hash], by simp only [shape_pair], fun h₁ h₂ _ => ?_,
      fun _ _ e => by omega, fun h => ?_⟩
    · have hJ : s.party x ≠ X.J ∧ s.party (across x) ≠ X.J := by rcases place_cases hx with rfl | rfl; exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
      obtain rfl : ms = ms' := el h₁
      rw [Macs, if_neg hJ.1] at m m'
      rw [m, m', tops hx hJ.2]
      simp only [shape_bits_dealer, shape_levels, shape_mac, and_self]
    · have hJ := held_link R.started.honest h
      rw [u hJ, show tagsFor s mu X.one x = tagsFor s mu X.two x from funext fun k => by rw [tagsFor, tagsFor, hJ, tags_same hX]]
      rcases place_cases hx with rfl | rfl
      · simp [shape]
      · rw [show ms = ms' from el (other 2 hJ)]
  have m₁ := m₁.mono W₄.one.later
  have m₁' := m₁'.mono W₄.two.later
  refine .pure W₄.twins (spoke h₃ R (k₄.trans (k₃.trans (k₂.trans c₁.chan_eq))) (k₄'.trans (k₃'.trans (k₂'.trans c₁'.chan_eq)))
    (sealed_low le_rfl) (fun x h => ?_) (fun x h => ?_)
    ((before R).1.own R.drewA (by omega) (fun _ => ⟨VP, ms, c, (W₂.trans (W₃.trans W₄)).one.later.T _ _ eP,
      pr.mono (W₃.trans W₄).one.later, fun x hx => ?_⟩) (by omega))
    ((before R).2.own R.drewB (by omega) (fun _ => ⟨VP, ms', c', ?_, R.views ▸ pr'.mono (W₃.trans W₄).two.later, fun x hx => ?_⟩)
      (by omega)))
  · obtain rfl : 0 = x := not_not.1 (mt Sess.due_one.2 h)
    exact ⟨rfl, rfl⟩
  · rcases place_cases (Sess.due_one.1 h).symm with rfl | rfl
    exacts [⟨_, _, rfl, rfl, alike (by decide) m₁ m₁' u₁⟩, ⟨_, _, rfl, rfl, alike (by decide) m₂ m₂' u₂⟩]
  · rcases place_cases hx with rfl | rfl
    exacts [⟨_, rfl, m₁⟩, ⟨_, rfl, m₂⟩]
  · rw [R.views, ← W₄.twins.T]
    exact (W₂.trans (W₃.trans W₄)).one.later.T _ _ eP
  · rw [R.views]
    rcases place_cases hx with rfl | rfl
    exacts [⟨_, rfl, m₁'⟩, ⟨_, rfl, m₂'⟩]

/-- Reply `E + 2`: the verdicts. -/
theorem judges (hX : X.Ok) (h₁ : X.OpSpecs) (h₂ : X.ProofSpecs) (h₃ : X.CarSpec)
    (R : X.Ready D z a b s mu 0 (s.C.E + 2) slots d old old' w w' inbox inbox') :
    Goal X a b s mu (s.C.E + 2) old old' w w' inbox inbox' := by
  unfold Goal dealerRound
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine (verdict_sync hX h₁ h₂ R (by decide) (.rfl R.inv.twins)).bind
    fun _ _ a₁ b₁ W₁ ⟨m₁, m₁', t₁, p₁, i₁, i₁', o₁, o₁', j₁, j₁'⟩ => (verdict_sync hX h₁ h₂ R (by decide) W₁).bind
    fun _ _ a₂ b₂ W₂ ⟨m₂, m₂', t₂, p₂, i₂, i₂', o₂, o₂', j₂, j₂'⟩ => ?_
  subst o₁' o₂' o₁ o₂
  refine .pure W₂.twins (spoke h₃ R (Calm.chan_eq (W₁.trans W₂).one) (Calm.chan_eq (W₁.trans W₂).two) (fun m x e h => ?_) (fun x h => ?_)
    (fun x h => ?_) ((before R).1.own R.drewA (by omega) (by omega) fun _ x hx => ?_)
    ((before R).2.own R.drewB (by omega) (by omega) fun _ x hx => ?_))
  · obtain rfl : s.C.E + 1 = m := by omega
    rcases place_cases (Sess.due_one.1 h) with rfl | rfl
    exacts [⟨_, _, i₁, i₁'⟩, ⟨_, _, i₂, i₂'⟩]
  · obtain rfl : x = 0 := not_not.1 (mt due_two.2 h)
    exact ⟨rfl, rfl⟩
  · rcases place_cases (due_two.1 h) with rfl | rfl <;> exact ⟨_, _, rfl, rfl, .rfl⟩
  · rcases place_cases hx with rfl | rfl
    exacts [⟨_, _, rfl, by rw [i₁]; exact j₁.mono W₂.one.later⟩, ⟨_, _, rfl, by rw [i₂]; exact j₂⟩]
  · rcases place_cases hx with rfl | rfl
    exacts [⟨_, _, rfl, by rw [i₁']; exact j₁'.mono W₂.two.later⟩, ⟨_, _, rfl, by rw [i₂']; exact j₂'⟩]
end Dealer

/-- **The dealer's replies.** -/
theorem Fix.dealerSpec (hX : X.Ok) (h₁ : X.OpSpecs) (h₂ : X.ProofSpecs) (h₃ : X.CarSpec) : X.DealerSpec := by
  rintro D z a b s mu y n slots d old old' w w' inbox inbox' R ⟨rfl, hn⟩ f f'
  unfold speak
  rw [if_pos rfl, if_pos rfl, R.blank]
  refine Fix.SyncO.map (show Dealer.Goal X a b s mu n old old' w w' inbox inbox' from ?_)
  by_cases low : n ≤ s.C.E
  · exact Dealer.deals hX h₃ R low
  rcases (show n = s.C.E + 1 ∨ n = s.C.E + 2 by omega) with rfl | rfl
  exacts [Dealer.proves hX h₁ h₂ h₃ R f f', Dealer.judges hX h₁ h₂ h₃ R]
end Stateless.Steps.Ops
