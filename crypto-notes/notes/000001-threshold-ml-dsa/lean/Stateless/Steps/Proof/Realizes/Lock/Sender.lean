import Stateless.Steps.Proof.Realizes.Lock.Mono
import Stateless.Steps.Proof.Realizes.Lock.Match
import Stateless.Steps.Proof.Realizes.Lock.Shares
/-! # Two runs in step: messages from honest senders

A message on a hidden link is the one in its sender's record. So an evaluator forms the halves that an honest dealer forms, and it
checks a proof on the tables, shares and levels that an honest prover kept. -/
noncomputable section
namespace Stateless.Steps.Ops.Fix
open Classical Finset Function Common Eval
open Nunatak.Engine (B64 decodeTag)
open Stateless.Sessions (Pieces Book label)

variable {P : Setup} {X : Fix P} {Memo τ : Type} {G : Game P Memo τ} {σ : St P} {s : Sess} {mu : Bytes} {x y : Place} {m n : ℕ}
  {views : ℕ → B64} {slots : ℕ → Slots} {c c' : Body P} {F : Pieces} {l : Dig} {w : Run P Memo} {msg : Msgs P}
variable (X) in
/-- The message `c` from `x` to `y` in round `m` is the one in the sender's record. -/
def From (G : Game P Memo τ) (σ : St P) (s : Sess) (mu : Bytes) (views : ℕ → B64) (m : ℕ) (x y : Place) (c : Body P) : Prop :=
  ∃ slots h, X.Base σ s mu x m slots h ∧ X.Own G σ s mu x m h.z h.msg ∧ (∀ j ≤ m, h.z.views j = views j) ∧ c = h.msg m x y
/-- **A message on a hidden link has a record.** -/
theorem Inv.carried {D z a b} (I : X.Inv D z a b) (bl : s.blank = s) (hl : mu.length = 64) (H : Hist a.T s (label mu) views slots n)
    (hm : m ≤ n) (d : s.Due m x y) (hx : ¬ X.Holds s x y) (k : X.Car a s views slots m x y c) (k' : X.Car b.1 s views slots m x y c') :
    X.From X.one a s mu views m x y c ∧ X.From X.two b.1 s mu views m x y c' := by
  rw [Car, if_neg hx] at k k'
  obtain ⟨u, e, rfl⟩ := k
  obtain ⟨u', e', rfl⟩ := k'
  obtain ⟨ρ, hρ⟩ := Option.ne_none_iff_exists'.1 (I.ownA.chan _ _ _ (e.trans_ne (Option.some_ne_none u)))
  have R := I.recs _ _ hρ
  obtain ⟨rfl, rfl, rfl, rfl, v, -⟩ := I.at_place hρ bl hl (H.take hm)
  have v' : ∀ j ≤ ρ.n, ρ.two.z.views j = views j := R.views_eq ▸ v
  have one {Memo : Type} {σ : St P} {h : Half P Memo} (B : X.Base σ ρ.s ρ.mu ρ.y ρ.n ρ.slots h) (v : h.z.views ρ.n = views ρ.n) {u}
      (e : σ.kept.chan (ρ.s.party ρ.y, ρ.s.party y, views ρ.n) = some u) : shape ρ.s ρ.n ρ.y y u = h.msg ρ.n ρ.y y := by
    obtain ⟨c, -, g, _, _, -, t⟩ := B.of_due d
    rw [if_neg hx, v, e] at t
    rw [g, Option.some.inj t.1]
  exact ⟨⟨_, _, R.baseA, R.ownA, v, one R.baseA (v _ le_rfl) e⟩, _, _, R.baseB, R.ownB, v', one R.baseB (v' _ le_rfl) e'⟩
/-- A hidden link carried one message at a view. -/
theorem Car.hidden {views' slots'} (h : X.Car σ s views slots m x y c) (h' : X.Car σ s views' slots' m x y c') (hx : ¬ X.Holds s x y)
    (e : views m = views' m) : c = c' := by
  rw [Car, if_neg hx] at h h'
  obtain ⟨u, k, rfl⟩ := h
  obtain ⟨u', k', rfl⟩ := h'
  rw [Option.some.inj (k.symm.trans (e ▸ k'))]
theorem Own.sums (o : X.Own G σ s mu y n w msg) (hy : y ≠ 0) : Sums G.F X.A s (label mu) (X.r G.F s (label mu)) y n w msg :=
  ⟨o.got, o.theirs hy, o.mine hy, o.shares hy⟩

/-! ## The dealer's halves -/
theorem Drew.halfD_eq (d : X.Drew σ s mu 0 n slots w) (hn : n ≤ s.C.E + 1) (v : ∀ j ≤ n, w.views j = views j) (x : Place) :
    halfD F X.A s l w x = X.canon F σ.2.S s l views n x := by
  unfold halfD Fix.canon
  rw [(d.stA (by decide)).2, (d.stB (by decide)).2, min_eq_left hn, upTo_strm_congr v, upTo_strm_congr v]
theorem From.dealt (f : X.From G σ s mu views m 0 2 c) (hm : m ≤ s.C.E) (hn : m ≤ n) :
    c.1 = dealtAt s m (X.canon G.F σ.2.S s (label mu) views n 2) := by
  obtain ⟨_, h, b, o, v, rfl⟩ := f
  rw [o.dealt rfl m (by omega), b.drew.halfD_eq (by omega) v]
  exact dealtAt_congr fun k i w hw => (canon_of_le hn 2 k i w hw).symm
theorem got_canon {N : ℕ} (hN : N ≤ s.C.E + 1) (hn : N ≤ n + 1) (f : ∀ m < N, X.From G σ s mu views m 0 2 (msg m 0 2)) {k i j v}
    (u : s.Uses k i) (hj : j < N) (e : s.C.dealtIn j v) :
    (∑ m ∈ range N, (msg m 0 2).1).at k i v = (X.canon G.F σ.2.S s (label mu) views n 2 k i).getD v 0 := by
  rw [← sum_dealtAt u hj e]
  exact congrArg (Planes.at · k i v) (sum_congr rfl fun m hm => have := mem_range.1 hm; (f m this).dealt (by omega) (by omega))
/-- An evaluator's halves are the dealer's, on what the shares of its round read. -/
theorem Drew.near_canon (d : X.Drew σ s mu y n slots w) (hy : y ≠ 0) (hn : n ≤ s.C.E + 1)
    (g : y = 2 → w.got = ∑ m ∈ range n, (msg m 0 2).1) (f : y = 2 → ∀ m < n, X.From G σ s mu w.views m 0 2 (msg m 0 2)) :
    Near s n (halfE G.F X.A s (label mu) y w) (X.canon G.F σ.2.S s (label mu) w.views n y) := by
  rcases place_cases hy with rfl | rfl
  · unfold halfE Fix.canon
    rw [if_pos rfl, if_pos rfl, (d.stA (by decide)).2, min_eq_left hn]
    exact fun _ _ _ _ _ => rfl
  · unfold halfE Fix.canon
    rw [if_neg (by decide), if_neg (by decide), (d.stB (by decide)).2, min_eq_left hn, g rfl]
    exact half₂_near fun k i u j hj v e => got_canon hn n.le_succ (f rfl) u hj e
/-- After the last deal they are the dealer's on all wires. -/
theorem Drew.eq_canon (d : X.Drew σ s mu y n slots w) (hy : y ≠ 0) (hn : s.C.E + 1 ≤ n)
    (g : y = 2 → w.got = ∑ m ∈ range (s.C.E + 1), (msg m 0 2).1)
    (f : y = 2 → ∀ m < s.C.E + 1, X.From G σ s mu w.views m 0 2 (msg m 0 2)) {k i} (u : s.Uses k i) :
    halfE G.F X.A s (label mu) y w k i = X.canon G.F σ.2.S s (label mu) w.views (s.C.E + 1) y k i := by
  rcases place_cases hy with rfl | rfl
  · unfold halfE Fix.canon
    rw [if_pos rfl, if_pos rfl, (d.stA (by decide)).2, min_eq_right hn]
  · unfold halfE Fix.canon
    rw [if_neg (by decide), if_neg (by decide), (d.stB (by decide)).2, min_eq_right hn, g rfl]
    exact half₂_eq fun j v e => got_canon le_rfl (Nat.le_succ _) (f rfl) u (Nat.lt_succ_of_le (dealt_lt e).2.2) e

/-! ## The proofs of honest senders -/
theorem Proved.fit {k₁ k₂ V₀ VP T₁ T₂ ms} {c : Coins P} (p : X.Proved σ k₁ k₂ V₀ VP T₁ T₂ ms c) (e : T₁.1.sum = s.slots x) :
    (fun (j : Fin 5) (i : Fin 128) => if (i : ℕ) < Nunatak.Engine.Check.count (s.slots x) j then ms j i else 0) = ms := by
  funext j i
  split_ifs with h
  · rfl
  · exact (p.1 j i (by rw [e]; omega)).symm
/-- What an honest dealer sent in reply `E + 1`. -/
theorem From.dealer (f : X.From G σ s mu views (s.C.E + 1) 0 y c) (hy : y ≠ 0) (hJ : s.party y ≠ X.J) :
    let h := X.canon G.F σ.2.S s (label mu) views (s.C.E + 1)
    (∃ VD ms cs, σ.T (.pub (.prover 0 (views (s.C.E + 1)) none)) = some VD ∧
      X.Proved σ (.seed s.S.E₂) (.seed s.S.E₁) (views 0) VD (dealerSide s true (h 1)) (dealerSide s false (h 2)) ms cs ∧
      (y = 1 → c.2.2.1 = cs) ∧ (y = 2 → c.2.1 = ms)) ∧
    c.2.2.2.2.2.1 = P.mac (X.held (.etaKey (s.party y) (views (s.C.E + 1)))) (topsOf s (h y)) ∧
    (∀ k p, decodeTag (c.2.2.2.2.2.2 k p) = some ((if s.kind = .attempts ∧ (k : ℕ) < s.list.length then
      G.tagsOf (label mu) (s.party y) (s.party (across y)) (s.item k) else 0) p)) ∧
    (s.party (across y) = X.J → σ.log.etas (views (s.C.E + 1)) = some (topsOf s (h (across y)))) := by
  obtain ⟨_, h, b, o, v, rfl⟩ := f
  obtain ⟨VD, ms, cs, e, p, k⟩ := o.proveD rfl rfl
  simp only [b.drew.halfD_eq le_rfl v, v 0 (Nat.zero_le _)] at p k
  rw [← v _ le_rfl]
  obtain ⟨mac, g, t⟩ := k y hy
  obtain ⟨_, -, t'⟩ := k (across y) (across_ne_zero y)
  rw [if_neg hJ] at t
  intro h'
  refine ⟨⟨VD, ms, cs, e, p, ?_, ?_⟩, ?_, fun k q => ?_, fun u => by rwa [if_pos u] at t'⟩
  · rintro rfl; rw [g, shape_coins, if_pos (by simp)]
  · rintro rfl; rw [g, shape_levels, ← p.fit (x := 0) (s.tables_sum fun _ _ => s.shape_dealer _ _)]
    simp only [true_and, true_or]
    funext j i
    split_ifs <;> rfl
  · rw [g, shape_mac, if_pos (by simp), t]
  · rw [g, shape_tags]
    simp only [true_and]
    split_ifs
    exacts [Nunatak.Engine.Facts.decode_encodeTag _, Nunatak.Engine.Facts.decode_zeroTag]
/-- The kept proof of an honest evaluator is on what the other evaluator took and sent. -/
theorem From.opener (f : X.From G σ s mu views (s.C.E + 1) (across y) y (msg (s.C.E + 1) (across y) y)) (v : s.Valid) (hy : y ≠ 0)
    (hJ : s.party y ≠ X.J) (ho : s.party (across y) ≠ X.J)
    (car : ∀ j < s.C.E + 2, ∀ x x', x = y ∨ x' = y → s.Due j x x' → X.Car σ s views slots j x x' (msg j x x'))
    (S : Sums G.F X.A s (label mu) (X.r G.F s (label mu)) y (s.C.E + 2) w msg) :
    ∃ VP T₁ cs pair, X.Viewed σ (across y) (views (s.C.E + 1)) (views 0) (pairKey s) (msg (s.C.E + 1) (across y) y).1 VP ∧
      σ.kept.prf VP = some ⟨.seed (s.party y), pairKey s, views 0, T₁,
        openerSide₂ s (across y) (X.r G.F s (label mu)) (w.mine + w.theirs) w.theirs, (msg (s.C.E + 1) (across y) y).2.1, cs, pair⟩ := by
  obtain ⟨_, h, b, o, vw, e⟩ := f
  have h0 := across_ne_zero y
  obtain ⟨sh, VP, ms, cs, k, p, g, -⟩ := o.proveE h0 rfl
  obtain ⟨-, s₂, s₃, -⟩ := o.sums h0
  obtain ⟨-, t₂, t₃, -⟩ := S
  rw [across_across hy] at p g s₂ s₃
  rw [vw _ le_rfl, vw 0 (Nat.zero_le _)] at k
  rw [vw 0 (Nat.zero_le _)] at p
  rw [min_eq_left (by omega)] at s₂
  rw [min_self] at s₃ t₂
  rw [min_eq_right (by omega)] at t₃
  have due {j x} (h1 : 1 ≤ j) (h2 : j ≤ s.C.E) (hx : x ≠ 0) : s.Due j x (across x) := (Sess.due_low h2).2 (.inr ⟨h1, hx, rfl⟩)
  have e₁ : h.z.mine = w.theirs := by
    rw [s₃, t₂, ← Ico_add_one_right_eq_Icc]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with lt | rfl
    · have d : s.Due j (across y) y := by simpa only [across_across hy] using due h1 (by omega) h0
      rw [(b.gave j lt y d).hidden (car j h2 _ _ (.inr rfl) d) (not_holds ho hJ) (vw j lt.le)]
    · rw [e]
  have e₂ : w.mine = h.z.theirs + (msg (s.C.E + 1) y (across y)).1 := by
    rw [s₂, t₃, ← Ico_add_one_right_eq_Icc, sum_Ico_succ_top (by omega)]
    refine congrArg (· + _) (sum_congr rfl fun j hj => ?_)
    obtain ⟨h1, h2⟩ := mem_Ico.1 hj
    have d : s.Due j y (across y) := due h1 (by omega) hy
    rw [(b.took j h2 y d).hidden (car j (by omega) _ _ (.inl rfl) d) (not_holds hJ ho) (vw j h2.le)]
  have last : OpensAt s (s.C.E + 1) (msg (s.C.E + 1) y (across y)).1 := by
    rw [← (car _ (by omega) _ _ (.inl rfl) (Sess.due_one.2 (across_ne y).symm)).shaped]
    exact opensAt_shape hy (by omega) _
  obtain ⟨pair, q⟩ := p.2.2 fun u => by
    rcases place_cases hy with rfl | rfl <;> simp_all [pairKey, KeyName.HeldBy, eq_comm]
  refine ⟨VP, openerSide₁ s (halfE G.F X.A s (label mu) (across y) h.z), cs, pair, by rwa [e, g], ?_⟩
  rw [q, e, g, e₂, ← e₁, add_right_comm, add_comm h.z.theirs,
    openerSide₂_congr v (fun _ _ _ => rfl) (last.seen (e := h.z.mine + h.z.theirs) le_rfl)]

/-! ## The two games -/
section Two
variable {D : Recs P} {z : Notes} {a : St P} {b : St P × Book} {d : Delivery P} {old old' : Msgs P} {w : Run P Unit} {w' : Run P Shown}
  {inbox inbox' out out' : Place → Option (Payload P)}
/-- If `J` is an evaluator, both games have one `r`. -/
theorem Ok.r_eq (hX : X.Ok) (hy : y ≠ 0) (hJ : s.party y = X.J) : X.r X.F s l = X.r (blank X.J X.n) s l := by
  funext k i
  unfold r publicPart
  refine congrArg (· + _) (sum_congr rfl fun j hj => congrFun₂ (hX.index_blank ?_) k i)
  rintro rfl
  rcases place_cases hy with rfl | rfl <;> simp [← hJ] at hj
/-- If both evaluators are honest, both games have the same halves. -/
theorem Ok.halfE_eq (hX : X.Ok) (hy : y ≠ 0) (ho : s.party (across y) ≠ X.J) (dA : X.Drew a s mu y n slots w)
    (dB : X.Drew b.1 s mu y n slots w') (v : w'.views = w.views) (g : y = 2 → w.got = w'.got) :
    halfE X.F X.A s l y w = halfE (blank X.J X.n) X.A s l y w' := by
  rcases place_cases hy with rfl | rfl
  · unfold halfE half₁
    rw [if_pos rfl, if_pos rfl, (dA.stA (by decide)).2, (dB.stA (by decide)).2, v, hX.index_blank (j := s.S.E₂) ho,
      strm_of_ne (j := s.S.E₂) ho]
  · unfold halfE half₂
    rw [if_neg (by decide), if_neg (by decide), (dA.stB (by decide)).2, (dB.stB (by decide)).2, v,
      hX.index_blank (j := s.S.E₁) ho, strm_of_ne (j := s.S.E₁) ho, g rfl]
theorem Drew.sums {slots' : ℕ → Slots} {u u' : Run P Memo} {r} (p : X.Drew σ s mu y m slots u) (p' : X.Drew σ s mu y (m + 1) slots' u')
    (hy : y ≠ 0) (v : ∀ j ≤ m, u.views j = u'.views j) (e : u'.got = u.got ∧ u'.mine = u.mine ∧ u'.theirs = u.theirs)
    (S : Sums F X.A s l r y m u old) : Sums F X.A s l r y m u' (extend s old (m + 1) y inbox out) := by
  have k (i : Party) (j) (hj : j ≤ min m (s.C.E + 1)) : upTo (min m (s.C.E + 1)) (X.strm σ.2.S i u.views) j =
      upTo (min (m + 1) (s.C.E + 1)) (X.strm σ.2.S i u'.views) j := by
    rw [upTo, upTo, if_pos hj, if_pos (by omega), strm_congr (v j (by omega))]
  refine S.congr hy (fun c j hj => ?_) (fun c j hj => ?_) e.1 e.2.1 e.2.2 (fun j hj x => extend_old (by omega))
    fun j hj => extend_gave (by omega) (across_ne y)
  · rw [(p.stA (by simp [c])).2, (p'.stA (by simp [c])).2, k _ j hj]
  · rw [(p.stB (by simp [c])).2, (p'.stB (by simp [c])).2, k _ j hj]
/-- The sums of the last reply hold on the new streams. -/
theorem Ready.sums (R : X.Ready D z a b s mu y (m + 1) slots d old old' w w' inbox inbox') (hy : y ≠ 0) :
    Sums X.one.F X.A s (label mu) (X.r X.one.F s (label mu)) y m w (extend s old (m + 1) y inbox out) ∧
    Sums X.two.F X.A s (label mu) (X.r X.two.F s (label mu)) y m w' (extend s old' (m + 1) y inbox' out') := by
  obtain ⟨ρ, e, rfl, rfl, rfl, rfl, -, rfl, rfl, v, k, k', -⟩ := R.prev m rfl
  have K := R.inv.recs _ _ e
  have v₁ : ∀ j ≤ ρ.n, ρ.one.z.views j = w.views j := fun j hj => by rw [v, update_of_ne (by omega)]
  exact ⟨K.baseA.drew.sums R.drewA hy v₁ (by rw [k]; exact ⟨rfl, rfl, rfl⟩) (K.ownA.sums hy),
    K.baseB.drew.sums R.drewB hy (by rw [K.views_eq, R.views]; exact v₁) (by rw [k']; exact ⟨rfl, rfl, rfl⟩) (K.ownB.sums hy)⟩
/-- Both games take a message of steps 1 to 5, or both refuse. -/
theorem Ready.body (R : X.Ready D z a b s mu y (m + 1) slots d old old' w w' inbox inbox') (x : Place) {α β : Type} {M}
    {f : Body P → OptionT (Code P Unit) α} {f' : Body P → OptionT (Code P Shown) β} {Q : α → β → St P → St P → Prop}
    (k : (∃ c c', inbox x = some (.sealed c) ∧ inbox' x = some (.sealed c')) →
      X.SyncO M a b (f (bodyOf (inbox x))) (f' (bodyOf (inbox' x))) Q) :
    X.SyncO M a b (bodyFrom inbox x >>= f) (bodyFrom inbox' x >>= f') Q := by
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, H⟩ := R.prev m rfl
  have yes {c c'} (e : inbox x = some (.sealed c)) (e' : inbox' x = some (.sealed c')) :
      X.SyncO M a b (bodyFrom inbox x >>= f) (bodyFrom inbox' x >>= f') Q := by
    have := k ⟨c, c', e, e'⟩
    rw [e, e'] at this
    unfold bodyFrom
    rw [e, e']
    exact this
  rcases e : d.from' x with _ | ⟨c | c | c | c, t⟩
  · unfold bodyFrom
    rw [(H.none x e).1, (H.none x e).2]
    exact .fail R.inv.twins
  · have := H.sealed x c t e
    split_ifs at this
    · exact yes this.1 (this.2.trans this.1)
    · obtain ⟨_, -, -, -, -, -, u, u'⟩ := this
      exact yes u u'
  all_goals
    obtain ⟨u, u', -⟩ := H.clear x _ t e nofun
    unfold bodyFrom
    rw [u, u']
    exact .fail R.inv.twins
end Two
end Stateless.Steps.Ops.Fix
