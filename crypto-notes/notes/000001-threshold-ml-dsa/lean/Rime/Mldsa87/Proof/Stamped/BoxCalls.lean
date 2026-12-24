import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.BoxRun
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Over
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g j : Table ρ W}
theorem right_of {β : Type} {x : Dealt.Call (Sg ρ W)} {a : Above ρ W} {t : BS ρ W} {p : U ρ W β} {f : β → x.Reply × Above ρ W}
    (h : host C' x a = f <$> p) (F' : x.Reply × Above ρ W × BS ρ W → ℝ≥0∞) :
    avg (right C' g j x (a, t)) F' = avg (run C' g j p t) fun r => F' ((f r.1).1, (f r.1).2, r.2) := by
  simp only [right, h, run_map, avg_map]; rfl
theorem left_of {β : Type} {x : Dealt.Call (Sg ρ W)} {s : State ρ W} {p : L ρ W β} {f : β → x.Reply × State ρ W}
    (h : answer C' (active true) x s = f <$> p) (F : x.Reply × State ρ W → ℝ≥0∞) :
    avg (fixed g (answer C' (active true) x s)) F = avg (fixed g p) fun r => F (f r) := by
  simp only [h, fixed_map, avg_map]; rfl
theorem step_s (x : Pt ρ W) : Step C' g j (.s x) := by
  intro s a t F F' _ tie _ le
  have e : fixed g ((active true).h s.kept.book x) = .pure (readAt g true s.kept.book x) := fixed_eval g (noDraw_reads noDraw_call ..)
  rw [left_of rfl, right_of rfl, tie.book, run_reads tie.books.ready, e, avg_pure, avg_pure]
  exact le _ _ _ _ fun _ => tie
theorem step_f (y : Bytes) : Step C' g j (.f y) := by
  intro s a t F F' _ tie _ le
  have e : fixed g ((active true).f s.kept.book y) = .pure (hashAt g true true s.kept.book y) :=
    fixed_eval g (noDraw_hashes noDraw_call ..)
  rw [left_of rfl, right_of rfl, tie.book, run_hashes, e, avg_pure, avg_pure]
  exact le _ _ _ _ fun _ => tie
theorem Books.keep {s s' : State ρ W} {a a' : Above ρ W} {t t' : BS ρ W} (x : Books g s a t)
    (log : ∀ y ∈ s.base.log, y ∈ s'.base.log) (binds : ∀ i S ct msg, (i, .bind S ct msg) ∈ s'.base.log → (i, .bind S ct msg) ∈ s.base.log)
    (A : s'.base.A = s.base.A) (plans : s'.kept.book.plans = s.kept.book.plans) (sent : s'.kept.sent = s.kept.sent)
    (signed : ∀ y ∈ s.kept.signed, y ∈ s'.kept.signed) (ha : a'.sent = a.sent)
    (ht : t'.book.slots = t.book.slots ∧ t'.book.said = t.book.said ∧ t'.book.given = t.book.given ∧ t'.bares = t.bares)
    (next : t'.book.next = commits s'.base.log)
    (linked : ∀ y x c, (s'.links y).other = some (x, c) → t'.book.toks x.n = some (y.1, x.S) ∧ t'.body x.n = x.body)
    (opened : ∀ i x c, (i, x, c) ∈ s'.kept.opened → t'.book.toks x.n = some (i, x.S))
    (toks : ∀ P ∈ s.kept.book.plans, ∀ h ∈ P.S.1, ∀ n, P.slot h = .inl n → t'.book.toks n = t.book.toks n)
    (asked : ∀ n ∈ t'.book.asked, n ∈ s'.kept.signed.map (·.2.1.n)) : Books g s' a' t' := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have under (D) : s'.kept.book.under D = s.kept.book.under D := by unfold Book.under; rw [plans]
  refine ⟨next, linked, opened, fun P hP => ?_, by rw [h1, plans]; exact x.only, asked, fun n c f e => ?_, fun i S ct msg m => ?_,
    fun ct k i m => ?_, fun y m => ?_⟩
  · obtain ⟨sl, e, a, b, c⟩ := x.slots P (plans ▸ hP)
    refine ⟨sl, h1 ▸ e, a, b, fun h m => (c h m).trans ?_⟩
    cases q : P.slot h with
    | inl n => simp only [Sum.getLeft?_inl, Option.filter_some, toks P (plans ▸ hP) h m n q]
    | inr d => rfl
  · obtain ⟨i, y, b, e, m, p, q, r⟩ := x.said n c f (h2 ▸ e)
    exact ⟨i, y, b, e, signed _ m, p, by unfold nameOf at q ⊢; rwa [under],
      r.more log A (under _) (fun _ => by rw [sent]) (fun _ => by rw [ha]) (by rw [h4])⟩
  · obtain ⟨y, b, e, m, p⟩ := x.heard i S ct msg (binds _ _ _ _ m); exact ⟨y, b, e, signed _ m, h2 ▸ p⟩
  · obtain ⟨y, b, e, m, p⟩ := x.sent ct k i (sent ▸ m); exact ⟨y, b, e, signed _ m, h2 ▸ p⟩
  · obtain ⟨i, z, b, e, m, p, q⟩ := x.given y (h3 ▸ m); exact ⟨i, z, b, e, signed _ m, p, given_mono log q⟩
theorem Tie.base {s a t} (x : Tie g s a t) {b : Dealt.State (Sg ρ W)} {a' : Above ρ W} {t' : BS ρ W} (group : b.group = s.base.group)
    (log : b.log = s.base.log) (rho : a'.rho = b.rho ∧ t'.rho = b.rho) (A : a'.A = b.A ∧ t'.A = b.A) (star : t'.star = b.star)
    (img : a'.img = b.img ∧ t'.img = b.img) (lost : t'.lost = b.lost)
    (shares : ∀ i, t'.shares i = (b.shares i).map (·.1) ∧ a'.keys i = (b.shares i).map (·.2))
    (ha : a'.group = a.group ∧ a'.log = a.log ∧ a'.book = a.book ∧ a'.links = a.links ∧ a'.sent = a.sent) (hA : b.A = s.base.A)
    (ht : t'.book = t.book ∧ t'.body = t.body ∧ t'.bares = t.bares) : Tie g { s with base := b } a' t' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  obtain ⟨e1, e2, e3⟩ := ht
  exact ⟨rho, A, star, img, lost, shares, h1.trans (x.group.trans group.symm), h2.trans (x.log.trans log.symm), h3.trans x.book,
    h4 ▸ x.links, x.books.keep (fun _ m => log ▸ m) (fun _ _ _ _ m => log ▸ m) hA rfl rfl (fun _ => id) h5
      ⟨by rw [e1], by rw [e1], by rw [e1], e3⟩ (by rw [e1]; exact log ▸ x.books.next) (by rw [e1, e2]; exact x.books.linked)
      (by rw [e1]; exact x.books.opened) (fun _ _ _ _ _ _ => by rw [e1]) (by rw [e1]; exact x.books.asked)⟩
theorem step_tries : Step C' g j .tries := by
  intro s a t F F' _ tie _ le
  rw [left_of rfl, right_of rfl, run_box]
  simp only [Dealt.answer, Box.answer, tie.star]
  split_ifs
  · refine (avg_bind ..).trans_le (le_of_le_of_eq ?_ (avg_bind ..).symm)
    refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
    exact le _ { s with base := { s.base with star := some r } } a { t with star := some r } fun _ =>
      tie.base rfl rfl tie.rho tie.A rfl tie.img tie.lost tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
  · exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
theorem step_deal (im) : Step C' g j (.deal im) := by
  intro s a t F F' _ tie _ le
  rw [left_of rfl, right_of rfl, run_box]
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  obtain ⟨⟨rho, A, ks, star, img, shares, lost, group, links, log⟩, lk, K⟩ := s
  obtain ⟨rho', A', star', img', shares', lost', bk, body, bares⟩ := t
  obtain rfl : star' = star := tie.star
  obtain rfl : img' = img := tie.img.2
  obtain rfl : A' = A := tie.A.2
  rcases star' with _ | _ | x <;> rcases img' with _ | img <;> try exact le _ _ _ _ fun _ => tie
  refine le _ _ _ _ fun _ => ?_
  exact tie.base rfl rfl tie.rho tie.A rfl ⟨rfl, rfl⟩ tie.lost tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
theorem step_load (i E k) : Step C' g j (.load i E k) := by
  intro s a t F F' _ tie _ le
  have e : t.shares i = none ↔ s.base.shares i = none := by rw [(tie.shares i).1, Option.map_eq_none_iff]
  rw [left_of rfl, right_of rfl, run_box]
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  obtain ⟨⟨rho, A, ks, star, img, shares, lost, group, links, log⟩, lk, K⟩ := s
  obtain ⟨rho', A', star', img', shares', lost', bk, body, bares⟩ := t
  obtain rfl : star' = star := tie.star
  obtain rfl : img' = img := tie.img.2
  obtain rfl : A' = A := tie.A.2
  rcases star' with _ | _ | x <;> rcases img' with _ | img <;> try exact le _ _ _ _ fun _ => tie
  simp only [e, Honest] at e ⊢
  by_cases h₁ : i ∉ W.C ∧ shares i = none
  swap
  · simp only [h₁, if_false]; exact le _ _ _ _ fun _ => tie
  simp only [h₁, not_false_eq_true, and_self, if_true]
  generalize (if i ∈ C'.1 then E else update E C' x.2) = E'
  split_ifs with h₂ h₃
  · refine le _ _ _ _ fun _ => ?_
    refine tie.base rfl rfl tie.rho tie.A rfl tie.img tie.lost (fun h => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
    by_cases e : h = i
    · subst e; simp only [update_self]; exact ⟨rfl, rfl⟩
    · simp only [update_of_ne e]; exact tie.shares h
  · exact absurd rfl h₃
  · contradiction
  · refine le _ _ _ _ fun _ => ?_
    exact tie.base rfl rfl tie.rho tie.A rfl tie.img rfl tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩
theorem step_name (gid vs) : Step C' g j (.name gid vs) := by
  intro s a t F F' live tie _ le
  have e (i) : (a.keys i).isSome = (s.base.shares i).isSome := by rw [(tie.shares i).2, Option.isSome_map]
  rw [left_of rfl]
  refine (avg_pure ..).trans_le (le_trans ?_ ((avg_map ..).trans (avg_pure ..)).ge)
  simp only [tie.img.1, tie.group, e, Honest, comp_def]
  rcases hi : s.base.img with _ | img
  · exact le _ _ _ _ fun _ => tie
  by_cases h : s.base.group = none ∧ ∀ i ∉ W.C, (s.base.shares i).isSome
  swap
  · simp only [h, if_false]; exact le _ _ _ _ fun _ => tie
  simp only [if_pos h]
  refine le _ _ _ _ fun _ => ?_
  have b := tie.books
  exact { tie with
    img := ⟨rfl, tie.img.2.trans hi⟩
    group := by simp [tie.rho.1, tie.A.1]
    books := b.keep (fun _ => id) (fun _ _ _ _ => id) rfl rfl rfl (fun _ => id) rfl ⟨rfl, rfl, rfl, rfl⟩ b.next b.linked b.opened
      (fun _ _ _ _ _ _ => rfl) b.asked }
def after (s : State ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (k : Link ρ W) (notes : List (Note (Gs ρ W))) (K : Kept ρ W) : State ρ W :=
  ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) k, K⟩
def later (a a' : Above ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (k : Link ρ W) (notes : List (Note (Gs ρ W))) : Above ρ W :=
  { a' with links := update a.links (i, l) k, log := notes.map (i, ·) ++ a.log }
def Asked (C' : PieceSet (Gs ρ W)) (g j : Table ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) (x : Req ρ W) : Prop :=
  ∀ s a t G E k (F : (Option x.Rep × List (Note (Gs ρ W))) × State ρ W → ℝ≥0∞)
    (F' : (Option x.Rep × List (Note (Gs ρ W))) × Above ρ W × BS ρ W → ℝ≥0∞),
  Live g true true s → Tie g s a t → s.base.group = some G → s.base.shares i = some (E, k) → (∀ r s', ¬ Live g true true s' → F (r, s') = 0) →
  (∀ r s' a' t', (Live g true true s' → Tie g s' a' t') → F (r, s') ≤ F' (r, a', t')) →
  avg (fixed g (step (active true) G i E k (roomOf s.base G.gid free) (commits s.base.log) x (s.links (i, l)) s.kept))
    (fun r => F ((r.1.1, r.1.2.2), after s i l r.1.2.1 r.1.2.2 r.2)) ≤
  avg (run C' g j (request G i k a (roomOf s.base G.gid free) x (a.links (i, l))) t)
    fun r => F' ((r.1.1.1, r.1.1.2.2), later a r.1.2 i l r.1.1.2.1 r.1.1.2.2, r.2)
theorem step_request {i l free x} (h : Asked C' g j i l free x) : Step C' g j (.request i l free x) := by
  intro s a t F F' live tie dead le
  have same : avg (fixed g (pure ((none, []), s) : L ρ W _)) F ≤
      avg ((run C' g j (pure ((none, []), a)) t).map fun r => (r.1.1, r.1.2, r.2)) F' :=
    (avg_pure ..).trans_le (le_trans (by exact le _ _ _ _ fun _ => tie) ((avg_map ..).trans (avg_pure ..)).ge)
  have hk := (tie.shares i).2
  rcases hG : s.base.group with _ | G
  · simpa only [answer, right, host, tie.group, hG] using same
  rcases hE : s.base.shares i with _ | ⟨E, k⟩
  · simpa only [answer, right, host, tie.group, hG, hk, hE, Option.map] using same
  rw [left_of (by simp only [answer, hG, hE]; rfl), right_of (by simp only [host, tie.group, hG, hk, hE, Option.map]; rfl)]
  have := h s a t G E k F F' live tie hG hE dead le
  simpa only [roomOf, after, later, hG, ← tie.log] using this
theorem Tie.after {s a t} (x : Tie g s a t) (i l) {k k' : Link ρ W} (hk : k' = strip k) (notes) {K : Kept ρ W} {bk : Book ρ W}
    (book : bk = K.book) {st} {b : Box.Book ρ W} {body bares}
    (books : Books g (Over.after s i l k notes K) (later a { a with book := bk, sent := st } i l k' notes)
      { t with book := b, body := body, bares := bares }) :
    Tie g (Over.after s i l k notes K) (later a { a with book := bk, sent := st } i l k' notes)
      { t with book := b, body := body, bares := bares } :=
  { x with
    log := congrArg _ x.log
    book := book
    links := fun y => by
      by_cases e : y = (i, l)
      · simp only [e, later, Over.after, update_self, hk]
      · simp only [later, Over.after, update_of_ne e, x.links]
    books := books }
theorem Tie.more {s a t} (x : Tie g s a t) (i l) {k k' : Link ρ W} (hk : k' = strip k) (old : ∀ y ∈ k.other, y ∈ (s.links (i, l)).other)
    (notes) (hn : ∀ y ∈ notes, y = .offer) {K : Kept ρ W} (book : K.book = s.kept.book) (opened : K.opened = s.kept.opened)
    (sent : K.sent = s.kept.sent) (signed : ∀ y ∈ s.kept.signed, y ∈ K.signed) {A : Finset (Fin W.qC)}
    (asked : ∀ n ∈ A, n ∈ K.signed.map (·.2.1.n)) :
    Tie g (Over.after s i l k notes K) (later a a i l k' notes) { t with book := { t.book with asked := A } } := by
  refine x.after i l hk notes (x.book.trans book.symm) (x.books.keep (fun _ => List.mem_append_right _) (fun h S ct msg m => ?_) rfl
    (by simp only [Over.after, book]) sent signed rfl ⟨rfl, rfl, rfl, rfl⟩ (x.books.next.trans ?_) (fun y z c e => ?_)
    (by simp only [Over.after, opened]; exact x.books.opened) (fun _ _ _ _ _ _ => rfl) asked)
  · refine (List.mem_append.1 m).resolve_left fun m => ?_
    obtain ⟨y, m, e⟩ := List.mem_map.1 m
    rw [hn y m] at e; cases e
  · simp only [Over.after, commits, List.countP_append, right_eq_add, List.countP_eq_zero, List.mem_map]
    rintro _ ⟨y, m, rfl⟩; simp [hn y m]
  · by_cases q : y = (i, l)
    · subst q; simp only [Over.after, update_self] at e; exact x.books.linked _ _ _ (old _ e)
    · simp only [Over.after, update_of_ne q] at e; exact x.books.linked _ _ _ e
theorem Tie.idle {s a t} (x : Tie g s a t) (i l) :
    Tie g (Over.after s i l (s.links (i, l)) [] s.kept) (later a a i l (a.links (i, l)) []) t :=
  x.more i l (x.links _) (fun _ => id) [] (by simp) rfl rfl rfl (fun _ => id) x.books.asked
theorem ks_offer (K : Kept ρ W) : ∃ l : Seed → _, fixed g (offer (active true) K) =
    (unif Seed).map fun r => (g (.s (.handle r)), { K with log := l r }) := by
  choose l e using fun r => gives_look (g := g) (.handle r) K
  refine ⟨l, (ks_bind ..).trans ?_⟩
  rw [ks_up, PMF.bind_map]
  exact (congrArg (PMF.bind · _) (PMF.bind_pure _)).trans (congrArg _ (funext e))
theorem asked_offer (i l free) : Asked C' g j i l free .offer := by
  intro s a t G E k F F' live tie _ _ _ le
  simp only [step, request]
  split_ifs
  · obtain ⟨lg, e⟩ := ks_offer (g := g) s.kept
    rw [ks_bind, e, run_bind, run_sample, PMF.bind_map, PMF.bind_map, avg_bind, avg_bind]
    refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le ?_
    simp only [comp_def]; rw [run_then (run_s _), run_pure, avg_pure]
    refine le _ _ _ _ fun _ => ?_
    exact tie.more i l (k := { s.links (i, l) with offer := some (g (.s (.handle r))) })
      (k' := { a.links (i, l) with offer := some (g (.s (.handle r))) }) (by rw [tie.links]; rfl) (fun _ => id) [.offer] (by simp)
      (K := { s.kept with log := lg r }) rfl rfl rfl (fun _ => id) tie.books.asked
  · exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.idle i l).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
end Rime.Mldsa87.Share.Over
