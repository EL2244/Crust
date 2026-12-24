import Rime.Mldsa87.Proof.BoxLateAskGo
import Rime.Mldsa87.Proof.BoxLateOff
open Rime.Constants
noncomputable section
set_option linter.unusedSectionVars false
namespace Rime.Mldsa87.Box.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Tokens (Head realHead lateHead)
open Rime.Lemmas.GadgetBinding (piPMF)
open Rime.Lemmas.OneRound.Tok (scheme)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] {C' : PieceSet (Gs ρ W)} {O : Opener ρ Cn}
  {G : (z : Deep ρ W) → z.Ans} {m : Mid ρ W} {n tk : Fin W.qC} {mu : Dig} {i : Fin ρ.n} {a : Slot ρ W}
theorem bodyAt_asked (hx : ∀ R w, m.x.2 n ≠ .plain R w) {m' : Mid ρ W} (hA : m'.k.A = m.k.A) (hx' : m'.x.2 = m.x.2)
    (ha : m'.book.asked = insert n m.book.asked) (hb : m'.x.1.body = m.x.1.body) : bodyAt O m' = bodyAt O m := by
  funext n'
  unfold bodyAt bodyOn
  rw [hA, hx', ha, hb]
  by_cases c : n' = n
  · subst c
    cases e : m.x.2 n' with
    | plain R w => exact (hx R w e).elim
    | lead => rfl
    | mute => rfl
  · cases m.x.2 n' with
    | plain R' w' => exact if_congr (by rw [mem_insert, or_iff_right c]) rfl rfl
    | lead => rfl
    | mute => rfl
theorem answered_inv (ok : Inv O m) (h : m.book.may n tk mu = some (i, a)) (hy : m.x.2 n ≠ .mute) (x : Fin ρ.K → Bytes)
    (o : Outs ρ) : Inv O (answered m n a (tk, mu) x o) := by
  refine ⟨ok.ok.give h _ x, ok.lead, ok.plain, ok.loaded, fun n' e => ?_, ok.blank⟩
  by_cases c : n' = n
  · subst c; exact (hy e).elim
  · exact (update_of_ne c ..).trans (ok.quiet n' e)

theorem fillL_head (m : Mid ρ W) (v) : (fillL m v).x.head = m.x.1.head := rfl
theorem fillL_body (m : Mid ρ W) (v) : (fillL m v).x.body = v := rfl
theorem fillL_bares (m : Mid ρ W) (v) : (fillL m v).x.bares = m.x.1.bares := rfl
theorem fillL_book (m : Mid ρ W) (v) : (fillL m v).book = m.book := rfl
theorem fillL_k (m : Mid ρ W) (v) : (fillL m v).k = m.k := rfl
theorem fillL_share (m : Mid ρ W) (v) : (fillL m v).share = m.share := rfl
theorem fillR_img (m : Mid ρ W) (V) : (fillR m V).x.img = m.x.2 := rfl
theorem bias_coin (p : ℝ) : Lemmas.OneRound.Tok.bias p = coin p := rfl
theorem nonces_any (A : Mat) (R : Fin ρ.m → Pair) (w : Fin ρ.K → Vec 8 Fq) (u u' : Mixes ρ) :
    nonces O A (.plain R w) u = nonces O A (.plain R w) u' := rfl
theorem bodyAt_away {m' : Mid ρ W} (hA : m'.k.A = m.k.A) (hx' : m'.x.2 = m.x.2) (ha : m'.book.asked = insert n m.book.asked)
    (hb : m'.x.1.body = m.x.1.body) (q : PMF (Body ρ)) : update (bodyAt O m') n q = update (bodyAt O m) n q := by
  funext n'
  by_cases c : n' = n
  · subst c; rw [update_self, update_self]
  · rw [update_of_ne c, update_of_ne c]
    unfold bodyAt bodyOn
    rw [hA, hx', ha, hb]
    cases m.x.2 n' with
    | plain R' w' => exact if_congr (by rw [mem_insert, or_iff_right c]) rfl rfl
    | lead => rfl
    | mute => rfl
theorem plain_answer {β : Type} {F : β × Front ρ W (Kept ρ W) → ℝ≥0∞} {F' : β × Front ρ W (Staged ρ W) → ℝ≥0∞}
    (H : Next O G F F') {R : Fin ρ.m → Pair} {w : Fin ρ.K → Vec 8 Fq} (hx : m.x.2 n = .plain R w) {X : Mid ρ W} {b : Body ρ}
    (ok : Inv O (used X n X.book b)) (y : β) (hXA : X.k.A = m.k.A) (hXx : X.x.2 = m.x.2)
    (hXa : X.book.asked = insert n m.book.asked) (hXb : X.x.1.body = m.x.1.body) :
    mean (piPMF (bodyAt O m)) (fun v => F (y, fillL (used X n X.book b) (update v n b))) ≤
      mean (piPMF (planAt O G (used X n X.book b))) fun V => F' (y, fillR (used X n X.book b) V) := by
  have e := H y _ ok
  rwa [used_bodyAt (m := X) (by rw [hXx]; exact hx) (insert_eq_of_mem (by rw [hXa]; exact mem_insert_self _ _)).symm,
    bodyAt_away hXA hXx hXa hXb, mean_pi_put, mean_pure] at e
theorem go_left {Φ : Outs ρ → ℝ≥0∞} {y : Img ρ} (N : Pair) (u : Mixes ρ) (p : Fin ρ.K → Option Pick)
    (Ψ : (Fin ρ.K → Pair × Pair) → (Fin ρ.K → Bool) → ℝ≥0∞)
    (h : ∀ z f, Ψ z f ≤ Φ fun k => (f k, worth N y.cols (u k) (p k) (z k))) :
    mean (nonces O m.k.A y u) (fun z => mean (each ρ.K fun k => toss ρ N (p k) (z k).1) (Ψ z)) ≤
      mean (each ρ.K fun k => out O m.k.A N y k (u k) (p k)) Φ := by
  rw [← mean_outs]
  exact mean_mono _ fun z _ => mean_mono _ fun f _ => h z f
theorem go_any {m : Mid ρ W} (ok : Inv O m) {tk mu} (h : m.book.may n tk mu = some (i, a)) (hy : m.x.2 n ≠ .mute)
    (F' : Option (Option (Fin ρ.K → Bool × Option (Vec 7 Fq))) × Front ρ W (Staged ρ W) → ℝ≥0∞) :
    mean (each ρ.K fun k => out O m.k.A (m.share i a.S) (m.x.2 n) k (digitsAt G (tk, mu) k) ((pickedAt m.k.A G a (tk, mu)).2 k))
      (fun o => mean (piPMF (planAt O G (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o))) fun V =>
        F' (some (some fun k => ((o k).1, if (m.book.give n a (.inl (tk, mu)) (fun k => (o k).1)
            (pickedAt m.k.A G a (tk, mu)).1).Released a (.inl (tk, mu)) k then
            some (a.sum fun n' => update m.x.1.bares n (fun k => (o k).2) n' k) else none)),
          fillR (answered m n a (tk, mu) (pickedAt m.k.A G a (tk, mu)).1 o) V)) =
    mean (piPMF (planAt O G m)) fun V => mean (reply O .real (fillR m V) n tk mu i a (digitsAt G (tk, mu))
      (pickedAt m.k.A G a (tk, mu)).1 (pickedAt m.k.A G a (tk, mu)).2) F' := by
  by_cases hfull : (a.full m.x.2 tk).isSome
  · exact go_full ok h hfull F'
  · exact go_part ok h hfull hy F'
theorem step_ask (n : Fin W.qC) (tk : Fin W.qC) (mu : Dig) : Step C' O G (.ask n tk mu) := by
  intro m ok hw F F' H
  simp only [left, right, mean_map]
  by_cases hgate : ∃ i a, (m.book.may n tk mu).filter (fun _ => ¬ m.lost) = some (i, a) ∧ Tests G tk mu
  swap
  · have e : (m.book.may n tk mu).filter (fun _ => ¬ m.lost) = none ∨ ¬ Tests G tk mu := by
      rcases hf : (m.book.may n tk mu).filter (fun _ => ¬ m.lost) with _ | ⟨i, a⟩
      · exact .inl rfl
      · exact .inr fun t => hgate ⟨i, a, hf, t⟩
    have l (v) := held_idle (G := G) (C' := C') (H := lateHead O) (sv := O.serves) (r := fillL m v) e
    have r (V) := staged_idle (G := G) (C' := C') (O := O) (r := fillR m V) e
    simp only [l, r, mean_pure]; exact H none m ok
  obtain ⟨i, a, hg, t⟩ := hgate
  have hmay : m.book.may n tk mu = some (i, a) := (Option.filter_eq_some_iff.1 hg).1
  obtain ⟨hs, hm, hi, hn, hu⟩ := may_facts ok hmay
  obtain ⟨ht, -, hlead⟩ := ok.ok.may_seat hmay
  have hna : n ∉ m.book.asked := (Book.may_iff.1 hmay).2.2.2.1
  have l (v) := held_ask (G := G) (C' := C') (H := lateHead O) (sv := O.serves) (r := fillL m v) hg t F
  have r (V) := staged_ask (G := G) (C' := C') (O := O) (r := fillR m V) hg t F'
  simp only [l, r, fillL_head, fillL_body, fillL_bares, fillL_book, fillL_k, fillL_share, fillR_img]
  have stop1 : Inv O ({ m with book := m.book.stop n } : Mid ρ W) :=
    ⟨ok.ok.stop (by rw [ht]; rfl), ok.lead, ok.plain, ok.loaded, ok.quiet, ok.blank⟩
  by_cases hnt : n = tk
  · subst hnt
    have hL : Leads i a.S := hlead.1 rfl
    simp only [if_true]
    rcases ok.lead n i a.S ht hL with ⟨hx, hl⟩ | ⟨R, d, hx, hl⟩
    · simp only [hl, hx, Img.stops, mean_pure', Option.elim_none, if_true]
      exact keep H stop1 (bodyAt_asked (m := m) (fun R w e => by rw [hx] at e; cases e) rfl rfl rfl rfl)
        (planAt_congr rfl rfl rfl rfl rfl rfl) (some none)
    · have hy : m.x.2 n ≠ .mute := by rw [hx]; nofun
      simp only [hl, hx, Img.stops, mean_mix, bias_coin]
      rw [mean_comm (piPMF (bodyAt O m)) (coin O.fails), mean_comm (piPMF (planAt O G m)) (coin O.fails)]
      refine mean_mono _ fun b _ => ?_
      cases b
      · simp only [Bool.false_eq_true, if_false, mean_map]
        rw [cond_cells O m.k.A hw R d (digitsAt G (n, mu))]
        simp only [mean_map, Option.elim_some, respond]
        refine le_trans ?_ (go_any ok hmay hy F').le
        rw [mean_comm (piPMF (bodyAt O m))]
        refine le_trans (mean_mono _ fun z _ => (mean_comm _ _ _).le) ?_
        rw [hx]
        refine go_left (m := m) (y := .lead R d) _ _ _ _ fun z f => ?_
        have eb (pts : Fin ρ.K → Bytes) (o : Outs ρ) : bodyAt O (answered m n a (n, mu) pts o) = bodyAt O m :=
          bodyAt_asked (m := m) (fun R' w' e => by rw [hx] at e; cases e) rfl rfl rfl rfl
        refine le_trans (le_of_eq ?_) (H _ _ (answered_inv ok hmay hy _ fun k =>
          (f k, worth (m.share i a.S) R (digitsAt G (n, mu) k) ((pickedAt m.k.A G a (n, mu)).2 k) (z k))))
        rw [eb]
        rfl
      · simp only [if_true, mean_pure', Option.elim_none]
        exact keep H stop1 (bodyAt_asked (m := m) (fun R w e => by rw [hx] at e; cases e) rfl rfl rfl rfl)
          (planAt_congr rfl rfl rfl rfl rfl rfl) (some none)
  · have hL : ¬ Leads i a.S := fun h => hnt (hlead.2 h)
    obtain ⟨R, w, hx⟩ := ok.plain n i a.S ht hL
    have hy : m.x.2 n ≠ .mute := by rw [hx]; nofun
    simp only [if_neg hnt]
    rw [mean_pi_redraw _ n, bodyAt_open hx hna, mean_map]
    simp only [update_self, realHead, mean_map, hx, Img.stops]
    rw [mean_comm (piPMF (planAt O G m)) (abortLaw ρ)]
    refine le_trans (mean_mono _ fun z _ => (mean_comm _ _ _).le) ?_
    rw [mean_comm]
    refine mean_mono _ fun b _ => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, Option.elim_some, respond, mean_map]
      refine le_trans ?_ (go_any ok hmay hy F').le
      refine le_trans (mean_mono _ fun z _ => (mean_comm _ _ _).le) ?_
      rw [hx, nonces_any (O := O) m.k.A R w 0 (digitsAt G (tk, mu))]
      refine go_left (m := m) (y := .plain R w) _ _ _ _ fun z f => ?_
      have ok₁ := answered_inv ok hmay hy (pickedAt m.k.A G a (tk, mu)).1 fun k =>
        (f k, worth (m.share i a.S) R (digitsAt G (tk, mu) k) ((pickedAt m.k.A G a (tk, mu)).2 k) (z k))
      have ok₂ := used_inv ok₁ hx ok₁.ok rfl (fun _ _ => rfl) (bodyOf R z)
      let y : (Call.ask n tk mu : Call ρ W).Reply := some (some fun k => (f k,
        if (m.book.give n a (.inl (tk, mu)) f (pickedAt m.k.A G a (tk, mu)).1).Released a (.inl (tk, mu)) k then
          some (a.sum fun n' => update m.x.1.bares n (fun k => worth (m.share i a.S) R (digitsAt G (tk, mu) k)
            ((pickedAt m.k.A G a (tk, mu)).2 k) (z k)) n' k) else none))
      refine le_trans (le_of_eq ?a) (le_trans (plain_answer H hx ok₂ y rfl rfl rfl rfl) (le_of_eq ?b))
      case b => rfl
      case a => rfl
    · simp only [if_true, Option.elim_none]
      refine le_trans (mean_mono _ fun z _ => keep_used H hx rfl
        (used_inv ok hx (ok.ok.stop (by rw [ht]; rfl)) rfl (fun _ _ => rfl) _) (planAt_congr rfl rfl rfl rfl rfl rfl) (some none)) ?_
      exact le_of_eq_of_le (by rfl) (mean_const _ _).le
end Rime.Mldsa87.Box.Late
