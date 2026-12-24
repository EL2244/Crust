import Pingo.Game.Inner.Nonces.Blind

/-! # Pingo: the secrets of an attempt are drawn when its state opens

Nothing reads them between the leaf and the call opens. So the state of stage 13 is that of stage 14 with the secrets of all
waiting attempts drawn afresh. -/
noncomputable section
namespace Pingo.Game
open Classical Function
open Common Ledger Order
variable {Γ : Family} {key : KeyOnly.Public} {part : Parts Γ} {C : Finset (Party Γ)} {T : Tapes Γ}
  {pick : Dig → Serial → Serial → Option Challenge} {l : Ledger Γ} {x : Inner Γ}

theorem Blind.stage (g : Good l) (ok : l.Allows C T pick x) (h₀ : ∀ pid b k j, x ≠ .leaf pid b k j)
    (h₁ : ∀ pid b k j w, x ≠ .cells pid b k j w) (h₂ : ∀ ct j last, x ≠ .opens ct j last) :
    stage C key part 13 l x = stage C key part 14 l x ∧ Blind (Waits l) (stage C key part 14 l x) := by
  cases x with
  | leaf => exact (h₀ _ _ _ _ rfl).elim
  | cells => exact (h₁ _ _ _ _ _ rfl).elim
  | opens => exact (h₂ _ _ _ rfl).elim
  | read | pool | list | point | toss | content | bind | view => exact ⟨rfl, Blind.base _⟩
  | tryLeaf | tryTurn | commit | trySd | tryGate | tryKey => exact ⟨rfl, fun _ _ => rfl⟩
  | coins | kappa | gate | reply | prove | weights | coin => exact ⟨rfl, Blind.pass fun _ _ => rfl⟩
  | part => exact ⟨rfl, Blind.parts _ _ _⟩
  | score => exact ⟨rfl, Blind.scores _ _ _ _ _ (fun w => w.2 ok.2.2.1) fun _ h w => w.2 (g.scored _ _ _ _ h)⟩
  | respond vw j =>
    refine ⟨rfl, Blind.responds _ _ fun x hx y hy w => w.2 ?_⟩
    obtain ⟨x', hx', -, y', hy', p, -, ⟨_, _, -, e, -⟩, -⟩ := ok
    obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    exact g.scored _ _ _ _ fun n => Option.some_ne_none _ (e.symm.trans n)
theorem stage_comm (g : Good l) (ok : l.Allows C T pick x) (s : St Γ) :
    (sample (s.spread (waiting key part l)) >>= stage C key part 13 l x).Same
      (stage C key part 14 l x s >>= fun r => (r.1, ·) <$> sample (r.2.spread (waiting key part (⟨x, r.1⟩ :: l)))) := by
  by_cases h₀ : ∃ pid b k j, x = .leaf pid b k j
  · obtain ⟨pid, b, k, j, rfl⟩ := h₀
    refine fun _ h t => ext_mean fun φ => ?_
    simp only [stage, Nat.reduceLT, if_true, if_false, pure_bind, waiting_leaf g ok, ← St.spread_bind, ← St.start_eq,
      mean_lawWith_sample_seq, mean_lawWith_map, mean_lawWith_sample, mean_bind, mean_map]
  by_cases h₁ : ∃ pid b k j w, x = .cells pid b k j w
  · obtain ⟨pid, b, k, j, w, rfl⟩ := h₁
    obtain ⟨-, -, L, hL, -⟩ := id ok
    replace hL : l.layout pid = some L := hL
    refine fun _ h t => ext_mean fun φ => ?_
    simp only [stage, Nat.reduceLT, if_true, if_false, pure_bind, waiting_cells g ok hL, ← St.spread_bind, hL, Option.elim_some,
      St.commit_eq (n := 13) (by omega), mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
    rw [mean_comm (unif _), mean_bind]
  by_cases h₂ : ∃ ct j last, x = .opens ct j last
  · obtain ⟨ct, j, last, rfl⟩ := h₂
    obtain ⟨⟨z, r⟩, ⟨pid, b, L⟩, p, shut, -⟩ := id ok
    replace p : l.place ct = some (pid, b, L) := p
    obtain ⟨y, q, all⟩ := g.reply _ _ _ r
    obtain rfl : y = (pid, b, L) := Option.some.inj (q.symm.trans p)
    have comm := (Blind.opens (P := fun i => Waits l i ∧ ¬ InBlock pid b j i) (key := key) (part := part) ct j last fun y hy k w => by
      cases p.symm.trans hy; exact w.2 ⟨rfl, rfl, rfl⟩).comm (d := fun i => if InBlock pid b j i then PMF.pure else waiting key part l i)
      fun i n => by
        split_ifs with c
        · rfl
        · exact waiting_off i fun w => n ⟨w, c⟩
    have split : s.spread (waiting key part l) = (s.spread fun i =>
        if InBlock pid b j i ∧ i.2.2.1 ∈ List.finRange _ then due key part l i else PMF.pure).bind
        (St.spread fun i => if InBlock pid b j i then PMF.pure else waiting key part l i) := by
      rw [St.spread_bind]
      refine congrArg (s.spread ·) (funext fun i => funext fun y => ?_)
      by_cases c : InBlock pid b j i
      · simp only [c, List.mem_finRange, and_self, if_true, PMF.bind_pure]
        obtain ⟨rfl, rfl, rfl⟩ := c
        rw [waiting, if_neg shut]
      · simp only [c, false_and, if_false, PMF.pure_bind]
    have late : stage C key part 14 l (.opens ct j last) s = (List.finRange _).foldlM (fun s k => if k < L.size then
        (l.twist pid b k j).elim (pure s) fun w => sample (s.draw key part L pid b k j w) else pure s) s >>=
        opens key part 13 l ct j last := by
      simp only [stage, Nat.reduceLT, if_false]
      unfold opens
      obtain ⟨all, whole⟩ : ∃ all, List.finRange (2 ^ 16) = all := ⟨_, rfl⟩
      rw [whole]
      simp only [p, Option.elim_some, Nat.reduceLT, if_true, if_false, pure_bind, St.nonce]
    refine fun σ h t => ?_
    simp only [waiting_opens g ok p]
    rw [late, split, bind_assoc, lawWith_seq _ (List.foldlM ..), fold_due h t (place_layout p) g all (List.nodup_finRange _),
      lawWith_sample_seq, PMF.bind_bind, PMF.bind_map]
    exact congrArg _ (funext fun s => comm s σ h t)
  push Not at h₀ h₁ h₂
  obtain ⟨e, b⟩ := Blind.stage (key := key) (part := part) g ok h₀ h₁ h₂
  have same (a) : waiting key part (⟨x, a⟩ :: l) = waiting key part l :=
    funext fun i => waiting_cons g ok i (h₀ _ _ _ _) (h₁ _ _ _ _) fun _ _ _ h => (h₂ _ _ _ h).elim
  simp only [e, same]
  exact b.comm waiting_off s

/-- The state of stage 13 from that of stage 14. -/
def filled (key : KeyOnly.Public) (part : Parts Γ) (t : Whole Γ) : PMF (Whole Γ) :=
  (t.1.2.2.spread (waiting key part t.1.1)).map fun s => ((t.1.1, t.1.2.1, s), t.2)
theorem St.mem_spread {d} {s s' : St Γ} (h : s' ∈ (s.spread d).support) : ∃ f, s.fill f = s' :=
  let ⟨f, _, e⟩ := (PMF.mem_support_map_iff ..).1 h; ⟨f, e⟩
theorem noncesAt : StepAt 13 fun _ _ => 0 := fun Γ C key part D N g _ _ => by
  simp only [ENNReal.ofReal_zero, add_zero, runAt]
  refine mean_mono _ fun T _ => mean_mono _ fun E _ => mean_mono _ fun H _ => ?_
  have run := run_kernel (h := hostAt 13 C key part) (h' := hostAt 14 C key part) (filled key part) (Inv := fun t => Good t.1.1)
    (o := fun _ => false) (δ := 0) (φ := verdict 13 key) (φ' := verdict 14 key) ?_ ?_ (verdict_le 13 key) ?_
    (Prog.Calls.none D 0).law (t := first T E H) Good.nil
  · have e : waiting key part ([] : Ledger Γ) = fun _ => PMF.pure := funext fun i => waiting_off i fun ⟨⟨_, h⟩, _⟩ => nomatch h
    simpa only [filled, first, e, St.spread_pure, PMF.pure_map, mean_pure, mul_zero, add_zero] using run
  · rintro (y | x) ⟨⟨l, foul, s⟩, t⟩ g r hr <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hu; exact g
    · simp only [guarded] at hu
      split_ifs at hu with ok
      · obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hu; exact g.cons ok
      · rw [mem_lawWith_pure.1 hu]; exact g
  · rintro (y | x) ⟨⟨l, foul, s⟩, t⟩ g F -
    · simp only [filled, hostAt, under, guarded, mean_map, mean_lawWith_map, mul_zero, add_zero]
      exact (mean_comm ..).le
    · simp only [filled, hostAt, under, guarded, mean_map, mul_zero, add_zero]
      by_cases ok : l.Allows C s.tapes s.pick x
      · have := congrArg (mean · fun r => F (r.1.1, (⟨x, r.1.1⟩ :: l, foul, r.1.2), r.2))
          (stage_comm (key := key) (part := part) g ok s _ (ro fun _ => unif Out) t)
        simp only [mean_lawWith_sample_seq, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample] at this
        simp only [if_pos ok, mean_lawWith_map]
        refine (mean_congr _ fun s' hs => ?_).le.trans this.le
        obtain ⟨f, rfl⟩ := St.mem_spread hs
        rw [if_pos (show l.Allows C (s.fill f).tapes (s.fill f).pick x from ok), mean_lawWith_map]
      · simp only [if_neg ok, mean_lawWith_pure]
        refine (mean_congr _ fun s' hs => ?_).le
        obtain ⟨f, rfl⟩ := St.mem_spread hs
        rw [if_neg (show ¬ l.Allows C (s.fill f).tapes (s.fill f).pick x from ok), mean_lawWith_pure]
  · rintro a ⟨⟨l, foul, s⟩, t⟩ -
    rw [filled, mean_map]
    refine mean_le _ fun s' hs => ?_
    obtain ⟨f, rfl⟩ := St.mem_spread hs
    simp only [verdict, Nat.reduceLeDiff]
    exact le_rfl
theorem nonces : Nonces := Step.of_at (fun _ _ => le_rfl) noncesAt
end Pingo.Game
