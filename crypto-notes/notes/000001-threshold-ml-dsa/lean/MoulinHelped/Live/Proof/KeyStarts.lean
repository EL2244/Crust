import MoulinHelped.Live.Proof.Completes.Top
import MoulinHelped.Live.Proof.Keygen.Cap
import MoulinHelped.Live.Proof.Keys
import MoulinHelped.Live.Proof.Moves
/-! # Unfit keys, counted by the key generations that were started -/
open MoulinMajority MoulinMajority.Live
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α β : Type} {Bad : Mat → Pair → Prop} {δ : ℝ≥0∞}

theorem serve_opens (hG : G.Ok) (g : Oracles) (p : Prog (Move G) Move.Reply α) : ∀ k z, Law.Calls opensKey p k → Reached (g := g) z →
    ∀ r ∈ (fixed g (p.serve middleHost z)).support, Reached (g := g) r.2 ∧ cnt 0 r.2.1 ≤ cnt 0 z.1 + k := by
  induction p with
  | ret a => intro k z _ h r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨h, Nat.le_add_right ..⟩
  | draw q f ih => intro k z c h r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b k z (c b hb) h r hr
  | ask x f ih =>
    intro k z c h r hr
    rw [show (Prog.ask x f).serve middleHost z = middleHost x z >>= fun y => (f y.1).serve middleHost y.2 from rfl, fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hy' : y ∈ (step Task.plan (midMode g) x z).support := fixed_midHost g x z ▸ hy
    have free : ¬ CoordRuns.Holds ({} : CoordRuns G) x := by
      clear * -
      cases x with | online y => cases y <;> simp [CoordRuns.Holds] | _ => simp [CoordRuns.Holds]
    obtain ⟨reached, le⟩ := ih y.1 _ y.2 (c.2 y.1) (h.tail ⟨x, free, y.1, hy'⟩) r hr
    have one := cnt_moves (moves_of hG (planned G hG) hy')
    have := c.1
    exact ⟨reached, by dsimp only at one; omega⟩
theorem records_opens (hG : G.Ok) (hδ : mean (unif Mat) (fun A => mean keyLaw fun k => ind (Bad A k)) ≤ δ) {m r : ℕ} (A : Adversary G α)
    (moves : Law.Calls (fun _ => true) (A ()) m) (opens : Law.Calls opensKey (A ()) r) :
    lazy Ora.law (middleGame A fun _ => badKey Bad) (fun _ => none) true ≤ r * (δ + (1024 * m : ℕ) * .ofReal (1 / 2 ^ 251)) := by
  have : ∀ z : Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  let last (_ : α) (z : World G × State G × Bool) : X Bool := if (keysOf z).length ≤ r then badKey Bad z else pure false
  have cut := keys_cut (Bad := Bad) hG r hδ A moves last fun g o z h ne => by
    by_cases few : (keysOf z).length ≤ r
    · have := badKey_spec hG h (by rwa [show last o z = badKey Bad z from if_pos few] at ne)
      exact ⟨this.1, few, this.2⟩
    · exact absurd ((congrArg (fixed g · true) (show last o z = pure false from if_neg few)).trans
        ((PMF.pure_apply false true).trans (if_neg nofun))) ne
  have l := lazy_le Ora.law (middleGame A fun _ => badKey Bad) (middleGame A last) (pure false) 1 0 fun g => by
    rw [one_mul, add_zero]
    refine le_add_right ?_
    simp only [middleGame, fixed_bind, PMF.bind_apply]
    refine mean_mono _ fun u hu => ?_
    obtain ⟨reached, le⟩ := serve_opens hG g (A ()) r _ opens Relation.ReflTransGen.refl u hu
    by_cases ne : fixed g (badKey Bad u.2) true = 0
    · exact ne.trans_le zero_le
    · obtain ⟨ds, W, -⟩ := invM hG logged_carriedM reached (badKey_spec hG reached ne).1
      have few : (keysOf u.2).length ≤ r := (length_keysOf _).trans ((makes_le_cnt hG W.sane).trans (le.trans_eq (Nat.zero_add r)))
      exact (congrArg (fixed g · true) (show last u.1 u.2 = badKey Bad u.2 from if_pos few)).ge
  rw [one_mul, add_zero, show lazy Ora.law (pure false : X Bool) (fun _ => none) true = 0 from (PMF.pure_apply false true).trans (if_neg nofun),
    add_zero] at l
  exact l.trans cut

section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool} {c' : Q' → Bool}
theorem calls_after {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {m : ℕ} (hf : ∀ a, P a → Law.Calls c (f a) m) :
    ∀ {n b}, Law.Calls c p n → Cost p b P → Law.Calls c (p.bind f) (n + m) := by
  induction p with
  | ret a => exact fun _ h => Law.calls_mono (hf a h) (Nat.le_add_left ..)
  | draw p k ih => exact fun h h' b hb => ih b (h b hb) (h' b hb)
  | ask x k ih => exact fun h h' => ⟨h.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (h.2 r) (h'.2 r)) (by have := h.1; omega)⟩
theorem serve_none {H : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop}
    (hH : ∀ x s, I s → c x = false → Law.Calls c' (H x s) 0 ∧ ∃ b, Cost (H x s) b fun y => I y.2) (p : Prog Q R α) :
    Law.Calls c p 0 → ∀ s, I s → Law.Calls c' (p.serve H s) 0 := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw p k ih => exact fun h s hs b hb => ih b (h b hb) s hs
  | ask x k ih =>
    intro h s hs
    have e : c x = false := by have := h.1; cases hx : c x; · rfl
                               · rw [hx] at this; cases this
    obtain ⟨h0, b, hb⟩ := hH x s hs e
    exact calls_after (m := 0) (fun y hy => ih y.1 (by simpa only [Nat.zero_sub] using h.2 y.1) y.2 hy) h0 hb
end
namespace Opens'
variable {t : Task G}
theorem of_map {p : Coordinator G α} {n} {f : α → β} (h : Opens' (f <$> p) n) : Opens' p n := fun s => Law.calls_map.1 (h s)
theorem lateS {i S} {p : PostCommit G β} {v cmd x new opens c due} {x' : Party G → Coordinator G (Response G)} (hx : ∀ j, forgetCommands (x j) = x' j) (h : ∀ j, Opens' (x' j) 0) :
    Opens' (forgetCommands (Recording.afterCommit t i S p v cmd x new opens c due)) 0 :=
  of_map (drop_late t i S p v cmd x new opens c due x' hx ▸ late_eq_lateD t i S p _ _ _ _ _ _ ▸ lateD true i S p _ _ _ _ _ _ h)
theorem waves (br i S c) (n : ℕ) : ∀ p signed, Opens' (forgetCommands (Recording.sessions t br i S c n p signed)) 0 := by
  induction n with
  | zero => exact fun _ _ => pure _
  | succ n ih =>
    intro p signed
    rw [Recording.sessions, drop_bind, drop_hearS]
    refine (hear _).then' fun a => ?_
    split
    · rw [drop_bind]
      refine then' ?_ fun y => ?_
      · split_ifs
        · rw [drop_map]
          exact (of_map (drop_fast t i S _ _ {} _ true c _ _ (fun j => drop_brief' _ _ _ _) ▸ fast _ _ _ _ _ _ _ fun _ => move (.online (.fastSign ..)))).map _
        · exact lateS (fun j => drop_wave' _ _ _) fun _ => move (.online (.sign ..))
      cases y
      · exact pure _
      · dsimp only
        rw [drop_bind, drop_hearS]
        exact (hear _).then' fun _ => by rw [drop_bind]; exact (ih _ _).then' fun _ => pure _
    · exact pure _
theorem batch (S : List (Party G)) (i key K n) : Opens' (forgetCommands (Recording.batch S i key K n)) 0 := by
  rw [Recording.batch, drop_bind, drop_early]
  refine then' ((early _ _ _ _ _).le (le_of_eq ?_)) fun y => ?_
  · split_ifs
    · exact sum_eq_zero fun j _ => by simp [opensKey, Task.cap]
    · rfl
  rcases y with y | ⟨κ, h, c⟩
  · exact pure _
  dsimp only
  rw [drop_bind]
  refine (lateS (fun j => drop_reply' _ _ _) fun _ => move (.reply ..)).then' fun y => ?_
  rcases y with y | ⟨_ | p, c⟩
  exacts [pure _, pure _, waves _ _ _ _ _ _ _]
theorem life (key : KeyInfo) (K n : ℕ) : ∀ p : Selector G, Opens' (forgetCommands (firstBatches key K n p)) 0 := by
  induction n with
  | zero => exact fun _ => pure _
  | succ n ih =>
    intro p
    rw [firstBatches, drop_bind, drop_hearS]
    refine (hear _).then' fun a => ?_
    split
    · rw [drop_bind]
      exact (batch _ _ _ _ _).then' fun _ => by rw [drop_bind]; exact (ih _).then' fun _ => pure _
    · exact pure _
end Opens'
theorem opens_ora (p : X α) : Law.Calls opensKey (p.via fun z => call (R := Move.Reply) (Move.online (G := G) (.ora z))) 0 :=
  calls_via_zero (R' := Move.Reply) (h := fun x => call (Move.online (G := G) (.ora x))) (fun _ => And.intro le_rfl fun _ => trivial) _
theorem network_opens (D : Driver G) (n : ℕ) : Law.Calls opensKey (network D n ()) D.runs := by
  refine calls_plus (m := 0) ?_ fun ⟨tale, ws⟩ => calls_plus (n := 0) (m := 0) ?_ fun _ => trivial
  · rw [besideT_drop]
    refine Law.calls_map.2 ?_
    rw [drop_bind, drop_hearS]
    change Law.Calls opensKey (Prog.serve _ (.ask (.inr ({}, {})) fun a : CorruptReply G => forgetCommands (do pure (a.key, ← firstBatches a.key
      (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n (startFrom (G := G) a))) {}) _) _
    rw [Prog.serve]
    refine calls_after (m := 0) (P := fun y => FaithfulState.Calm y.2) (b := D.runs * ((170 * G.n + 8250) * (1024 * (G.n + 1))))
      (fun y hy => serve_none (c := Sum.elim opensKey fun _ => false) (I := FaithfulState.Calm) (fun x s hs e => ?_) _ ?_ y.2 hy) ?_ ?_
    · rcases x with x | x
      · exact ⟨⟨by rw [show opensKey x = false from e]; exact le_rfl, fun _ => trivial⟩, 1, one_pos, fun _ => hs⟩
      · dsimp only [faithful]
        rw [if_neg fun e => hs.1 (by rcases e' : s.phase <;> simp [e'] at e ⊢)]
        exact ⟨opens_ora _, _, cost_answer D hs _⟩
    · rw [drop_bind]
      exact (Opens'.life _ _ _ _).then' (fun _ => .pure _) {}
    · dsimp only [faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Law.calls_map.2 ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      exacts [trivial, opens_keyed D _ _ _]
    · dsimp only [faithful]
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      refine Cost.map ?_
      cases ((G.members D.committee).sort (· ≤ ·)).head?
      · exact ⟨nofun, trivial, fun _ => trivial⟩
      · exact (cost_keyed D _ _ { left := n + 1 } ⟨trivial, fun _ => trivial⟩).mono le_rfl fun _ h => ⟨nofun, h⟩
  · induction ws with
    | nil => trivial
    | cons w l ih => rw [List.mapM_cons]; exact calls_plus (n := 0) (m := 0) (opens_ora _) fun _ => calls_plus (n := 0) (m := 0) ih fun _ => trivial
end MoulinHelped.Live
