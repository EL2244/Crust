import Graupel.Adaptive.Keygen.Proof.Wire.Masks.OwnSpeak
import Graupel.Adaptive.Keygen.Proof.Plays.OwnParts
/-! # The layer hides the secrets of h: the states after a message of h -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Point View Draw Reply honest)
open Graupel.Keygen.Whole.Order (Takes)
open Graupel.Keygen.Whole.Mirror (bind_same with_left)
open Graupel.Keygen.Links (Tools Seat Order Part Peer Message)
open Graupel.Release (Entry)
open MoulinUnaided (shareBits)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {c : Count} {e : Spare}
  {P : Stand} {k : Desk Λ} {z z' : Solo} {n n' : Notes Λ} {g g' : Config (scheme F T N)} {l l' : List Entry}
  {x y : Party → Point} {L L' : Party → Option Point} {m : Bool} {K : Party × Party → Key} {w : Vault Λ} {o : Order Λ} {b : Seat Λ}

/-- The view of h in the game with one party after the reply to round ι, for the committed values κ. -/
def valuedAt (ι : ℕ) (κ : Party → Moulin.F) (v : View) : View := if ι = 30 then { v with commits := κ } else v
/-- The relation after a message of h. -/
theorem tied_sent (fit : Plays.Fit T N h) (t : Tied T N h F P (k, g, l) (veiled h k x y L) (m, K, z, g', l') n) (points : Points N h P k z x L)
    (s : Sent N (k.seats h) o b) (out : ∀ j, w.store.2 j ⊆ k.fallen) (closed : (k.seats h).round = 30 → b.vows h = (k.seats h).vow)
    (κ : Party → Moulin.F) (fixed : z'.draw = z.draw ∧ z'.held = z.held ∧ z'.lift = z.lift ∧ z'.changed = z.changed)
    (round : z'.round = b.round) (sent : z'.sent = update z.sent b.round (valuedAt (k.seats h).round (update κ h w.pad) b.view))
    (dealing : (k.seats h).round = 23 → (∀ j, Peer N h j → w.given j = z'.given j) ∧ b.points = z'.given h ∧ b.draw = P.draw)
    (still : (k.seats h).round ≠ 23 → w.given = k.vault.given ∧ z'.given = z.given)
    (masks : (k.seats h).round = 22 → b.draw = Keygen.Links.masks P.masks) (draw : 24 ≤ (k.seats h).round → b.draw = (k.seats h).draw)
    {u : Point} (listing : (k.seats h).round = 28 → ∃ v, L' = update L h (some v) ∧ v.1 = 0 ∧ b.points = u + (z.given h - v) ∧
      b.view.list v = b.view.list (z.given h)) (other : (k.seats h).round ≠ 28 → L' = L ∧ (29 ≤ (k.seats h).round → u = x h))
    (cell : (k.seats h).round = 30 → n' (.inl (Λ.sid b.hist.1, h, b.opening)) =
      some (b.vow.1, b.vow.2 - shareBits (b.view.check b.held + w.pad))) (y') :
    let k₁ : Desk Λ := { moved k h b w with commits := κ, dealt := k.dealt || b.round = 24 }
    Tied T N h F P (k₁, g, l) (veiled h k₁ (update x h u) y' L') (m, K, z', g', l') n' := by
  intro k₁
  have r := s.range; have r' := s.round
  have order := t.order; have sync := t.sync; have G := t.games
  dsimp only at order sync G
  have hh := t.lead fit
  have none := not_stored order G hh (by omega) r.2
  have self : k₁.seats h = b := update_self ..
  have else' {j} (q : j ≠ h) : k₁.seats j = k.seats j := update_of_ne q ..
  have said (ι) : k₁.said h ι = if ι = b.round then some (b.hist, b.view) else k.said h ι := said_self (w := w) ι
  have named : k.named = true := by
    by_contra q; have := order.waits (by simpa using q); omega
  have early (q : (k.seats h).round ≤ 27) (j) : L j = Option.none := by
    rcases a : L j with _ | v
    · rfl
    · have := (points.got j v a).2.1; rw [order.unsent (by omega) (by omega)] at this; cases this
  have same {j} (q : j ≠ h) : L' j = L j := by
    by_cases a : (k.seats h).round = 28
    · obtain ⟨v, rfl, -⟩ := listing a; exact update_of_ne q ..
    · rw [(other a).1]
  have given (q : 24 ≤ (k.seats h).round) : z'.given = z.given := (still (by omega)).2
  refine ⟨t.safe, t.fallen, t.named, t.keys, t.record, order.moved s (fun q => ⟨?_, closed q⟩) κ _ ?_ out,
    ⟨_, y', L', rfl, fun j a a' => ?_, fun j ι a a' => ?_, fun j v a => ?_, fun j a a' => ?_, fun a a' => ?_, fun a => ?_, fun a j hj => ?_⟩,
    ⟨fixed.1.trans sync.draw, fixed.2.1.trans (sync.held.trans (by rw [self, s.held])), fixed.2.2.1.trans sync.lift,
      fun q => by simp [k₁, named] at q, fixed.2.2.2.trans sync.changed, fun q => ?_, fun q => ?_, fun _ _ => by rw [self, round],
      fun _ q => ?_, fun v q => ?_, fun v q => ?_⟩,
    Games.moved (n := n') { G with after := fun _ q => nomatch none.symm.trans q } order hh s κ _⟩
  · have := order.now h (by omega) (by omega); rw [q] at this; rw [this]; rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq, true_and]
    exact or_congr Iff.rfl (by omega)
  · by_cases q : j = h
    · subst q; rw [self] at a'; rw [(other (by omega)).1]; exact early (by omega) j
    · rw [else' q] at a a'; rw [same q]; exact points.early j a a'
  · by_cases q : j = h
    · subst q
      by_cases p : (k.seats j).round = 28
      · obtain ⟨v, rfl, -⟩ := listing p; simp
      rw [(other p).1]
      rw [said] at a'
      split_ifs at a' with q
      · exact points.late j _ (show 29 ≤ (k.seats j).round by omega) (by rw [order.now j (by omega) (by omega)]; rfl)
      · exact points.late j ι a a'
    · rw [same q]; exact points.late j ι a (by rwa [show k₁.said j = k.said j from update_of_ne q ..] at a')
  · by_cases q : j = h
    · subst q
      rw [self, update_self]
      by_cases p : (k.seats j).round = 28
      · obtain ⟨v', rfl, a1, a2, a3⟩ := listing p
        rw [update_self] at a; cases a
        rw [given (by omega)]
        exact ⟨a1, said_isSome (w := w) (by have := order.now j (by omega) (by omega); rw [p] at this; rw [this]; rfl), fun _ => a2, fun _ => a3⟩
      · rw [(other p).1] at a
        obtain ⟨a1, a2, a3, -⟩ := points.got j v a
        have late : 29 ≤ (k.seats j).round := by
          by_contra q; rw [points.early j (by omega) (by omega)] at a; cases a
        rw [given (by omega), s.points (by omega) p, (other p).2 late]
        exact ⟨a1, said_isSome (w := w) a2, a3, by omega⟩
    · rw [same q] at a
      obtain ⟨a1, a2, a3, a4⟩ := points.got j v a
      have late : 24 ≤ (k.seats h).round := by
        by_contra p; rw [early (by omega)] at a; cases a
      rw [else' q, update_of_ne q, given late]
      exact ⟨a1, said_isSome (w := w) a2, a3, a4⟩
  · rw [else' a, update_of_ne a]; exact points.other j a (same a ▸ a')
  · rw [self] at a' ⊢
    by_cases p : (k.seats h).round = 23
    · exact (dealing p).2.1
    have p' : (k.seats h).round ≠ 28 := fun p' => by obtain ⟨v, rfl, -⟩ := listing p'; simp at a
    rw [s.points p p', given (by omega)]
    exact points.own ((other p').1 ▸ a) (by omega)
  · obtain ⟨a1, a2⟩ := Bool.or_eq_false_iff.1 a
    rw [(still (by simp only [decide_eq_false_iff_not] at a2; omega)).2]; exact points.before a1
  · by_cases p : (k.seats h).round = 23
    · exact (dealing p).1 j hj
    have : k.dealt = true := by
      rcases Bool.or_eq_true_iff.1 a with a | a
      exacts [a, by simp only [decide_eq_true_eq] at a; omega]
    rw [(still p).2]; exact (congrFun (still p).1 j).trans (points.after this j hj)
  · rw [self] at q ⊢; exact masks (by omega)
  · rw [self] at q ⊢
    by_cases p : (k.seats h).round = 23
    exacts [(dealing p).2.2, (draw (by omega)).trans (sync.errors (by omega))]
  · rw [self] at q ⊢
    rw [Solo.view, round, sent, update_self, valuedAt, if_neg (by omega)]; rfl
  · rw [said] at q
    rw [sent]
    split_ifs at q with p
    · cases q; rw [p, update_self, valuedAt, if_neg (by omega)]
    · rw [update_of_ne p]; exact sync.list v q
  · rw [said] at q
    split_ifs at q with p
    · cases q
      rw [self, round, sent, ← p, update_self, valuedAt, if_pos (by omega)]
      exact ⟨rfl, rfl, cell (by omega)⟩
    · rw [order.unsent (by omega) (by omega)] at q; cases q

/-! ## The reply to the game with one party -/
/-- The reply for the streams y and the committed values κ. -/
def told (N : ℕ) (y : Party → Point) (κ : Party → Moulin.F) : Order Λ → Reply
  | .begin .. => .begin | .reply p .. => (p.cut N).reply y 0 κ 0 0
theorem takes_told {t} {v v' : View} {ι : ℕ} (q : Takes t v ι (told N 0 0 o) v') (y κ) : Takes t v ι (told N y κ o) (valuedAt ι κ v') := by
  rcases o with _ | ⟨p, _⟩
  · cases q; exact .begin
  · cases p <;> cases q <;> constructor <;> assumption
/-- With the answers in the table, the step of h in the game with one party draws nothing. -/
theorem law_reply {t : Answers × Notes Λ} {r : Reply} {v : View} (q : Takes (part t.1) z.view z.round r v) (last : z.round ≠ 31) :
    lawWith tables ((solo' T N F (.reply r) : Under T N F Λ _).serve (lifted T N h F c) (m, K, z, g', l')) t =
      let y := One.after T N h (fallen T N F g') z r v; .pure ((y.1, m, K, y.2, g', l'), t) := by
  obtain ⟨p, hp, -⟩ := q.reads
  rw [serve_reply, One.step_some last hp, lawWith_map, law_onOver, lawWith_map, One.law_of_takes q hp, PMF.pure_map, PMF.pure_map, PMF.pure_map]
theorem own_eq (k : Desk Λ) (a b : Seat Λ) (o u m) : own T N h F k a b o u m =
    (if a.round = 30 then searched N h b else pure k.commits) >>= fun κ =>
      u.elim (solo' T N F (.reply (told N k.vault.given (update κ h k.vault.pad) o))) pure >>= fun m' =>
        m'.elim (pure (none, { k with seats := update k.seats h { a with round := 0 } })) fun m' =>
          (fun _ => (some (dressed b.round m m'), { k with
            seats := update k.seats h { b with draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := if b.round = 24 then 0 else b.points }
            commits := κ, dealt := k.dealt || b.round = 24 })) <$>
            if a.round = 30 then opening h b (m'.padded.2.2.2 + k.vault.pad) else pure () := by
  unfold own
  by_cases q : a.round = 30 <;> simp only [q, if_true, if_false] <;> cases o <;> rfl
theorem mid_eq (k : Desk Λ) (g l m) (k' : Desk Λ) : midTail T N h F e k g l h (some m, none, k') =
    (if (k.seats h).round = 30 then searched N h (k'.seats h) else pure k'.commits) >>= fun κ =>
      (fun _ => (some m, { k' with commits := κ, dealt := k'.dealt || (k'.seats h).round = 24 }, g, l)) <$>
        if (k.seats h).round = 30 then opening h (k'.seats h) ((k.seats h).view.check (k.seats h).held + k'.vault.pad) else pure () := by
  unfold midTail
  dsimp only
  rw [if_neg (not_not.2 rfl)]
  by_cases q : (k.seats h).round = 30 <;> simp only [q, if_true, if_false] <;> rfl
/-- After a message of h that passes the guard. Z gives the message and the state in the game with one party. -/
theorem tail_sound {t : Answers × Notes Λ} {μ μ' : Message} {f : Draw} {u v : Point} {y' : Party → Point}
    {early : Option (Option Keygen.Whole.Message)} {b₁ : Lone T N F} (Z : (Party → Moulin.F) → Keygen.Whole.Message × Solo)
    (sound : k.Sound N h h o b w) (s : Sent N (k.seats h) o b)
    (reply : ∀ κ t', Holds t t' → lawWith tables ((early.elim (solo' T N F (.reply (told N y' (update κ h w.pad) o))) pure).serve
      (lifted T N h F c) b₁) t' = .pure ((some (Z κ).1, m, K, (Z κ).2, g', l'), t'))
    (same : ∀ κ, μ = dressed b.round μ' (Z κ).1)
    (check : (k.seats h).round = 30 → ∀ κ, (Z κ).1.padded.2.2.2 = (k.seats h).view.check (k.seats h).held)
    (tied : ∀ κ n', ((k.seats h).round = 30 → n' (.inl (Λ.sid b.hist.1, h, b.opening)) =
        some (b.vow.1, b.vow.2 - shareBits ((k.seats h).view.check (k.seats h).held + w.pad))) →
      let k₁ : Desk Λ := { moved k h b w with commits := κ, dealt := k.dealt || b.round = 24 }
      Tied T N h F P (k₁, g, l) (veiled h k₁ (update x h (if b.round = 24 then 0 else u)) y'
        (if (k.seats h).round = 28 then update L h (some v) else L)) (m, K, (Z κ).2, g', l') n') :
    Coupled (Alike T N h F P) 1 0 (lawWith tables (midTail T N h F e k g l h (settle N h k h o ((some μ, none, b), w))) t)
      (lawWith tables ((simTail T N h F e (veiled h k x y L) h o early v
        (settle N h (veiled h k x y L) h o ((some μ', none, bare b f u), regive y' w))).serve (lifted T N h F c) b₁) t) := by
  have r := s.round
  rw [settle_sound sound, settle_sound ((sound_veiled o b (bare b f u) y' rfl).2 sound), mid_eq, simTail]
  dsimp only
  rw [if_neg (not_not.2 rfl), own_eq, serve_seq, lawWith_seq, lawWith_seq]
  simp only [update_self]
  have first : (if ((veiled h k x y L).seats h).round = 30 then searched N h (bare b f u)
      else pure k.commits : Under T N F Λ _).serve (lifted T N h F c) b₁ =
      (·, b₁) <$> (if (k.seats h).round = 30 then searched N h b else pure k.commits) := by
    rw [veiled_seats, veil_round]
    split_ifs; exacts [serve_searched .., rfl]
  erw [first, lawWith_map, PMF.bind_map]
  refine bind_same _ fun κ hκ => ?_
  have holds : Holds t κ.2 := holds_law (calm_ite (q := pure k.commits) (reads_searched _) trivial) t κ hκ
  dsimp only [comp_apply]
  rw [serve_seq, lawWith_seq]
  erw [reply κ.1 κ.2 holds, PMF.pure_bind]
  dsimp only [Option.elim_some]
  have desk : ({ noted (veiled h k x y L) (moved (veiled h k x y L) h (bare b f u) (regive y' w)) h v with
      seats := update (update (veiled h k x y L).seats h (bare b f u)) h
        { bare b f u with draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := if b.round = 24 then 0 else u }
      commits := κ.1, dealt := k.dealt || b.round = 24 } : Desk Λ) =
      veiled h { moved k h b w with commits := κ.1, dealt := k.dealt || b.round = 24 } (update x h (if b.round = 24 then 0 else u)) y'
        (if (k.seats h).round = 28 then update L h (some v) else L) := by
    have a : ({ bare b f u with draw := ⟨0, 0, 0, 0, 0, 0, 0⟩, points := if b.round = 24 then 0 else u } : Seat Λ) =
        veil h h b (if b.round = 24 then 0 else u) := (if_pos rfl).symm
    rw [update_idem, a, veiled_update]
    simp only [noted, veiled, update_self, veil_round, show (k.seats h).round = 28 ∧ b.round = 29 ↔ (k.seats h).round = 28 by omega]
  simp only [update_self, veiled_seats, veil_round]
  by_cases q : (k.seats h).round = 30
  · rw [if_pos q, if_pos q, serve_map, opening, opening, serve_note, lawWith_map, lawWith_map, lawWith_map, law_write]
    erw [check q, law_write]
    simp only [PMF.pure_map]
    refine Coupled.pure ⟨congrArg some (same _), rfl, ?_⟩
    erw [desk]
    exact tied _ _ fun _ => by dsimp only; rw [update_self]
  · rw [if_neg q, if_neg q]
    refine Coupled.pure ⟨congrArg some (same _), rfl, ?_⟩
    erw [desk]
    exact tied _ _ fun a => absurd a q
end Graupel.Adaptive.Keygen.Wire.Hide
