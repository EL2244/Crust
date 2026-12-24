import Common.Hops.Proof.HiddenBase
import Rime.BoundSessions.Proof.Sessions.ShareBoxBind
open Common Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : Table ρ W} {j : Bytes → Out} {s : State ρ W} {a : Above ρ W} {t : BS ρ W}
  {G : Group (Gs ρ W)} {i : Fin ρ.n} {c : Session ρ W}
abbrev nonceLaw (ρ : Row) : PMF (Fin ρ.K → Pair) := each ρ.K fun _ => sampLaw (32 * ρ.V, 1) (ρ.V, 1)
theorem fixed_steers {n : ℕ} (f : Bytes → Out) (A T hidden mu) (w : Fin n → Vec 6 Fq) :
    fixed f (some <$> each n fun k => steer call A T hidden mu (w k) : P _) = .pure (some fun k => steerAt f A T hidden mu (w k)) := by
  have : NoDraw (some <$> each n fun k => steer call A T hidden mu (w k) : P _) :=
    noDraw_map _ (noDraw_each fun k => noDraw_steer noDraw_call A T hidden mu (w k))
  simp only [fixed_eval f this, eval_map, eval_each, eval_steer, eval_call]
theorem fixed_bindCall {n es bs e b} (r : Found g G s a t i c n es bs e b) (hi : i ∈ c.S.1) (hC : i ∉ W.C) (img : t.img = some G.img)
    (A : t.A = G.A) (sw : Wraps ρ) : fixed g.f (Sums.answer C' (.bind n i (c.sum - ∑ h, others g G i c e h - sw)) { t with contents := bs }) =
    (nonceLaw ρ).map fun x => (some fun k => cellOf (Common.image G.A (x k)), { t with
      contents := bs.set n { b with
        x := update b.x i (some x)
        picks := if ∀ h ∈ b.honest, (update b.x i (some x) h).isSome then
          some (picksAt g.f G c (∑ h, others g G i c e h + (sw - highs G.A x))) else none } }) := by
  have hh : i ∈ b.honest ∧ b.x i = none := ⟨by rw [Sums.Content.honest, r.S]; exact mem_sdiff.2 ⟨hi, hC⟩, r.x⟩
  simp only [Sums.answer, img, r.content, if_pos hh, A, r.spoilt, r.mu]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  show fixed g.f (_ >>= _) = _
  rw [fixed_bind]
  erw [PMF.pure_bind]
  simp only [comp_def]
  by_cases h : ∀ h ∈ b.honest, (update b.x i (some x) h).isSome
  · rw [if_pos h]; erw [if_pos ⟨Bool.false_ne_true, h⟩]
    rw [fixed_bind, fixed_steers, PMF.pure_bind]
    have e (k : Fin ρ.K) : (c.sum - ∑ h, others g G i c e h - sw) k + (cellOf (Common.image G.A (x k))).wrap =
        c.sum k - (∑ h, others g G i c e h + (sw - highs G.A x)) k := by
      simp only [Pi.sub_apply, Pi.add_apply, highs]; abel
    simp only [e]; rfl
  · rw [if_neg h]; erw [if_neg fun h' : _ ∧ _ => h h'.2]; rfl
theorem run_others (e : Entry ρ W) (t : BS ρ W) : run C' g j (each ρ.n fun h => if h ∈ c.S.1.erase i then
    (if h ∈ W.C then side (.pad G.gid h (c.commits h)) else pure (e.pads h)) else pure 0) t = .pure (others g G i c e, t) :=
  Quantum.lawWith_each fun h => by
    unfold others; split_ifs; exacts [run_side _, rfl, rfl]
theorem strip_other {k k' : Link ρ W} (h : strip k' = strip k) : strip (W := W) { k' with other := none } = strip { k with other := none } :=
  Prod.ext (strip_offer h :) rfl
theorem reveal_rest {n es bs e b} (tie : Tie g s a t) (inv : Inv g s) (hG : s.base.group = some G) (good : Good s i c)
    (r : Found g G s a t i c n es bs e b) (hi : i ∈ c.S.1) (hC : i ∉ W.C) {K : Kept ρ W} (grown : Grown g s.kept K) (l : ℕ × ℕ)
    (u : Dig) (tok tok' : Tok ρ) (cm : tok'.cm = tok.cm) (sw : tok'.sw = tok.sw) (msg : Bytes)
    {F : (Option Seed × List (Note (Gs ρ W))) × State ρ W → ℝ≥0∞} {F' : (Option Seed × List (Note (Gs ρ W))) × Above ρ W × BS ρ W → ℝ≥0∞}
    (le : ∀ r s' a' t', (Live g s' → Tie g s' a' t') → F (r, s') ≤ F' (r, a', t')) :
    (avg (unif Seed) fun sd => avg (nonceLaw ρ) fun x => F ((some sd, [.bind c.S c.ssid msg]),
      after s i l { s.links (i, l) with other := some ((u, { tok with sd := sd, x := x }), some c) } [.bind c.S c.ssid msg] { K with
        cells := update K.cells ((G.gid, i), sd) (some (tok.cm, tok.sw - highs G.A x)), opened := (i, { tok with sd := sd, x := x }, c) :: K.opened })) ≤
    avg (run C' g j (do
      let pad ← each ρ.n fun h => if h ∈ c.S.1.erase i then (if h ∈ W.C then side (.pad G.gid h (c.commits h)) else pure (e.pads h)) else pure 0
      (← box (.bind n i (c.sum - ∑ h, pad h - tok'.sw))).elim (pure ((none, { a.links (i, l) with other := none }, []), { a with entries := es }))
        fun hv => do
          let sd ← sample (unif Seed)
          pure ((some sd, { a.links (i, l) with other := some ((u, tok'), some c) }, [Note.bind c.S c.ssid msg]), { a with
            cells := update a.cells ((G.gid, i), sd) (some (tok.cm, tok.sw - fun h => (hv h).wrap))
            entries := es.set n { e with pads := update e.pads i (tok.sw - fun h => (hv h).wrap) } })) { t with contents := bs })
      fun r => F' ((r.1.1.1, r.1.1.2.2), later a r.1.2 i l r.1.1.2.1 r.1.1.2.2, r.2) := by
  obtain ⟨hA, -, himg, -⟩ := inv.named G hG
  obtain ⟨n', x', sd', cm', sw'⟩ := tok'
  obtain rfl : cm' = tok.cm := cm
  obtain rfl : sw' = tok.sw := sw
  rw [run_bind, run_others, PMF.pure_bind, run_bind, run_box, fixed_bindCall r hi hC (tie.img.2.trans himg) (tie.A.2.trans hA.symm),
    PMF.bind_map, avg_bind, Key.avg_comm]
  refine Share.avg_le_avg _ fun x _ => le_of_le_of_eq ?_ (avg_bind ..).symm
  refine Share.avg_le_avg _ fun sd _ => le_trans (le _ _ _ _ fun _ => ?_) (Eq.ge (avg_pure ..))
  refine tie_bind tie hG good r hi hC grown l ?_ { tok with sd := sd, x := x } msg _ rfl
  simp only [strip, Option.map, strip_offer (tie.links _)]
theorem avg_shown {β : Type} (tok : Tok ρ) (f : Tok ρ → Kept ρ W → Kept ρ W) (φ : Tok ρ → β) (K : Kept ρ W) (F : β × Kept ρ W → ℝ≥0∞) :
    avg (fixed g ((up (flat.shown tok) >>= fun b => (modify (f b) : KS ρ W Low.Ans PUnit) >>= fun _ => pure (φ b) : KS ρ W Low.Ans β) K)) F =
      avg (unif Seed) fun sd => avg (nonceLaw ρ) fun x => F (φ { tok with sd := sd, x := x }, f { tok with sd := sd, x := x } K) :=
  (avg_bind ..).trans (congrArg (avg _) (funext fun _ => (avg_bind ..).trans (congrArg (avg _) (funext fun _ => avg_pure ..))))
theorem asked_reveal (i l free u S cms sealed hds ctx M) : Asked C' g j i l free (.reveal u S cms sealed hds ctx M) := by
  intro s a t G E k F F' live tie hG hE dead le
  have idle : avg (fixed g ((pure (none, s.links (i, l), []) : KS ρ W _ _) s.kept))
      (fun r => F ((r.1.1, r.1.2.2), after s i l r.1.2.1 r.1.2.2 r.2)) ≤ avg (run C' g j (pure ((none, a.links (i, l), []), a)) t)
      fun r => F' ((r.1.1.1, r.1.1.2.2), later a r.1.2 i l r.1.1.2.1 r.1.1.2.2, r.2) :=
    (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l [] (tie.links _) rfl rfl rfl fun _ => id).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  have gone {K} (h : Grown g s.kept K) : avg (fixed g ((pure (none, { s.links (i, l) with other := none }, []) : KS ρ W _ _) K))
      (fun r => F ((r.1.1, r.1.2.2), after s i l r.1.2.1 r.1.2.2 r.2)) ≤
      avg (run C' g j (pure ((none, { a.links (i, l) with other := none }, []), a)) t)
      fun r => F' ((r.1.1.1, r.1.1.2.2), later a r.1.2 i l r.1.1.2.1 r.1.1.2.2, r.2) :=
    (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l [] (strip_other (tie.links _)) h.fields.1 h.fields.2.2.1 h.fields.2.1
      fun _ m => h.fields.2.2.2 ▸ m).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
  have link := congrArg Prod.snd (tie.links (i, l))
  simp only [strip] at link
  rcases hs : (s.links (i, l)).other with _ | ⟨⟨u', b⟩, _ | c'⟩ <;> rcases ha : (a.links (i, l)).other with _ | ⟨⟨u'', b'⟩, _ | c''⟩ <;>
    simp only [hs, ha, Option.map, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at link <;>
    simp only [step, request, hs, ha] <;> try exact idle
  obtain ⟨rfl, cm, sw, -⟩ := link
  simp only [cm]
  simp only [sw]
  split_ifs with h₁ h₂
  rotate_left
  · exact gone (.refl g _)
  · exact idle
  have ed : Hop.eval g.f (digest call G.pk (format ctx M) : P _) = take 64 (g.f (muIn g.f G.pk (format ctx M))) := eval_digest ..
  rw [ks_bind, fixed_onF g (p := digest call G.pk _) (fun _ => rfl) (noDraw_digest noDraw_call G.pk _), PMF.pure_bind, ks_bind, ed]
  erw [fixed_look g summed]
  rw [PMF.pure_bind, run_bind, run_digest, PMF.pure_bind]
  erw [run_side_bind]
  generalize hmu : take 64 (g.f (muIn g.f G.pk (format ctx M))) = mu
  dsimp only
  generalize hct : low g j _ = ct
  generalize hct' : readAt g _ _ = ct'
  obtain rfl : ct' = ct := hct'.symm.trans hct
  generalize hK : looked g _ _ = K
  have grown : Grown g s.kept K := hK ▸ (grown_heard g _ s.kept).trans (grown_looked g _ _)
  let c : Session ρ W := ⟨S, mu, ct', cms, sealed, hds⟩
  by_cases room : (roomOf s.base G.gid free).bind ct'
  swap
  · rw [if_neg room, if_neg room]; exact gone grown
  rw [if_pos room, if_pos room]
  refine (avg_shown b _ _ _ _).trans_le ?_
  by_cases ok : Good s i c
  swap
  · refine (Share.avg_zero _ fun sd _ => Share.avg_zero _ fun x _ => dead _ _ fun live' => ok ?_).trans_le bot_le
    exact good (live.1.named G hG).2.2.2.2 (live'.1.named G hG).2.2.2.2 live'.2 (congrArg _ grown.fields.2.2.1) fun _ => grown.mem
  have hC := live.1.honest i (by rw [hE]; rfl)
  by_cases old : a.find ct' < a.entries.length
  · obtain ⟨b₀, r⟩ := ready_old (c := c) tie hG ok old
    rw [if_pos old]
    exact reveal_rest tie live.1 hG ok r h₁.2.1 hC grown l u b b' cm sw _ le
  · have r := ready_new (i := i) (c := c) tie hG old ((congrArg List.length hmu).symm.trans (length_take _))
    have e : run C' g j (discard (box (.start S (toDig mu)))) t =
        .pure ((), { t with contents := t.contents ++ [⟨S, toDig mu, fun _ => none, none, false, fun _ => none⟩] }) := by
      erw [run_map, run_box]
      simp only [Sums.answer, if_pos (room_start live.1 tie hG old room), fixed_pure, PMF.pure_map]
    rw [if_neg old, run_bind, e, PMF.pure_bind]
    exact reveal_rest tie live.1 hG ok r h₁.2.1 hC grown l u b b' cm sw _ le
end Rime.BoundSessions.Share.Box
