import Rime.BoundSessions.Proof.Sessions.ShareBase
import Rime.BoundSessions.Proof.Sessions.ShareBoxRun
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : Table ρ W} {j : Bytes → Out}
theorem right_of {β : Type} {x : Dealt.Call (Sg ρ W)} {a : Above ρ W} {t : BS ρ W} {p : U ρ W β} {f : β → x.Reply × Above ρ W}
    (h : host C' x a = f <$> p) (F' : x.Reply × Above ρ W × BS ρ W → ℝ≥0∞) :
    avg (right C' g j x (a, t)) F' = avg (run C' g j p t) fun r => F' ((f r.1).1, (f r.1).2, r.2) := by
  simp only [right, h, run_map, avg_map]; rfl
theorem left_of {β : Type} {x : Dealt.Call (Sg ρ W)} {s : State ρ W} {p : L ρ W β} {f : β → x.Reply × State ρ W}
    (h : answer C' flat x s = f <$> p) (F : x.Reply × State ρ W → ℝ≥0∞) :
    avg (fixed g (answer C' flat x s)) F = avg (fixed g p) fun r => F (f r) := by
  simp only [h, fixed_map, avg_map]; rfl
theorem step_s (x : Pt ρ W) : Step C' g j (.s x) := by
  intro s a t F F' _ tie _ le
  have e : fixed g (flat.h x s.kept) = .pure (readAt g s.kept.cells x) :=
    (fixed_eval g (noDraw_reads noDraw_call ..)).trans (congrArg _ (eval_reads' g call _ x))
  rw [left_of rfl, right_of rfl, run_reads, e, avg_pure, avg_pure, tie.cells]
  exact le _ _ _ _ fun _ => tie
theorem step_f (y : Bytes) : Step C' g j (.f y) := by
  intro s a t F F' _ tie _ le
  rw [left_of rfl, right_of rfl, run_fips, avg_pure]
  exact (avg_pure _ _).trans_le (le _ _ _ _ fun _ => tie)
theorem Tie.base {s a t} (x : Tie g s a t) {b : Dealt.State (Sg ρ W)} {a' : Above ρ W} {t' : BS ρ W} (group : b.group = s.base.group)
    (log : b.log = s.base.log) (rho : a'.rho = b.rho ∧ t'.rho = b.rho) (A : a'.A = b.A ∧ t'.A = b.A) (star : t'.star = b.star)
    (img : a'.img = b.img ∧ t'.img = b.img) (lost : t'.lost = b.lost)
    (shares : ∀ i, t'.shares i = (b.shares i).map (·.1) ∧ a'.keys i = (b.shares i).map (·.2))
    (ha : a'.group = a.group ∧ a'.log = a.log ∧ a'.cells = a.cells ∧ a'.links = a.links ∧ a'.entries = a.entries)
    (ht : t'.contents = t.contents) (keep : s.base.group.isSome → t'.shares = t.shares) : Tie g { s with base := b } a' t' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  exact ⟨rho, A, star, img, lost, shares, h1.trans (x.group.trans group.symm), h2.trans (x.log.trans log.symm), h3.trans x.cells,
    h4 ▸ x.links, h5 ▸ ht ▸ x.length, h5 ▸ x.once, h5 ▸ x.cover, x.sent, fun e => h5 ▸ x.none (group ▸ e),
    fun G hG n e c he hc => Both.more (s := s) (s' := { s with base := b }) ⟨rfl, rfl, fun _ => id, fun _ m => log ▸ m⟩
      (keep (by rw [← group, hG]; rfl)) (x.both G (group ▸ hG) n e c (h5 ▸ he) (ht ▸ hc))⟩
theorem step_tries : Step C' g j .tries := by
  intro s a t F F' _ tie _ le
  rw [left_of rfl, right_of rfl, run_box]
  simp only [Dealt.answer, Sums.answer, tie.star]
  split_ifs
  · refine (avg_bind ..).trans_le (le_of_le_of_eq ?_ (avg_bind ..).symm)
    refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
    exact le _ { s with base := { s.base with star := some r } } a { t with star := some r } fun _ =>
      tie.base rfl rfl tie.rho tie.A rfl tie.img tie.lost tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ => rfl
  · exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
theorem step_deal (im) : Step C' g j (.deal im) := by
  intro s a t F F' _ tie _ le
  rw [left_of rfl, right_of rfl, run_box]
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  obtain ⟨⟨rho, A, ks, star, img, shares, lost, group, links, log⟩, lk, K⟩ := s
  obtain ⟨rho', A', star', img', shares', lost', cs⟩ := t
  obtain rfl : star' = star := tie.star
  obtain rfl : img' = img := tie.img.2
  obtain rfl : A' = A := tie.A.2
  rcases star' with _ | _ | x <;> rcases img' with _ | img <;> try exact le _ _ _ _ fun _ => tie
  refine le _ _ _ _ fun _ => ?_
  exact tie.base rfl rfl tie.rho tie.A rfl ⟨rfl, rfl⟩ tie.lost tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ => rfl
theorem step_load (i E k) : Step C' g j (.load i E k) := by
  intro s a t F F' live tie _ le
  have e : t.shares i = none ↔ s.base.shares i = none := by rw [(tie.shares i).1, Option.map_eq_none_iff]
  rw [left_of rfl, right_of rfl, run_box]
  refine (avg_pure ..).trans_le (le_trans ?_ (Eq.ge (avg_pure ..)))
  obtain ⟨⟨rho, A, ks, star, img, shares, lost, group, links, log⟩, lk, K⟩ := s
  obtain ⟨rho', A', star', img', shares', lost', cs⟩ := t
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
    refine tie.base rfl rfl tie.rho tie.A rfl tie.img tie.lost (fun h => ?_) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun n => ?_
    · by_cases e : h = i
      · subst e; simp only [update_self]; exact ⟨rfl, rfl⟩
      · simp only [update_of_ne e]; exact tie.shares h
    · obtain ⟨G, hG⟩ := Option.isSome_iff_exists.1 n
      have := (live.1.named G hG).2.2.2.1 i h₁.1
      simp [h₁.2] at this
  · exact absurd rfl h₃
  · contradiction
  · refine le _ _ _ _ fun _ => ?_
    exact tie.base rfl rfl tie.rho tie.A rfl tie.img rfl tie.shares ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl fun _ => rfl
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
  have n := tie.none h.1
  exact { tie with
    img := ⟨rfl, tie.img.2.trans hi⟩
    group := by simp [tie.rho.1, tie.A.1]
    none := fun _ => n
    both := fun G _ m e b he => by simp [n] at he }
def after (s : State ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (k : Link ρ W) (notes : List (Note (Gs ρ W))) (K : Kept ρ W) : State ρ W :=
  ⟨{ s.base with log := notes.map (i, ·) ++ s.base.log }, update s.links (i, l) k, K⟩
def later (a a' : Above ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (k : Link ρ W) (notes : List (Note (Gs ρ W))) : Above ρ W :=
  { a' with links := update a.links (i, l) k, log := notes.map (i, ·) ++ a.log }
def Asked (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (j : Bytes → Out) (i : Fin ρ.n) (l : ℕ × ℕ) (free : Bool) (x : Req ρ W) : Prop :=
  ∀ s a t G E k (F : (Option x.Rep × List (Note (Gs ρ W))) × State ρ W → ℝ≥0∞)
    (F' : (Option x.Rep × List (Note (Gs ρ W))) × Above ρ W × BS ρ W → ℝ≥0∞),
  Live g s → Tie g s a t → s.base.group = some G → s.base.shares i = some (E, k) → (∀ r s', ¬ Live g s' → F (r, s') = 0) →
  (∀ r s' a' t', (Live g s' → Tie g s' a' t') → F (r, s') ≤ F' (r, a', t')) →
  avg (fixed g (step flat G i E k (roomOf s.base G.gid free) (commits s.base.log) x (s.links (i, l)) s.kept))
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
theorem strip_offer {k k' : Link ρ W} (h : strip k' = strip k) : k'.offer = k.offer := congrArg Prod.fst h
theorem ks_bind {α β : Type} (p : KS ρ W (Low.Ans (ρ := ρ) (W := W)) α) (f : α → KS ρ W Low.Ans β) (K : Kept ρ W) :
    fixed g ((p >>= f) K) = (fixed g (p K)).bind fun r => fixed g (f r.1 r.2) := fixed_bind g (p K) _
theorem ks_up {α : Type} (p : L ρ W α) (K : Kept ρ W) : fixed g (up p K) = (fixed g p).map (·, K) := fixed_map g _ p
theorem ks_offer (K : Kept ρ W) :
    fixed g (offer flat K) = (unif Seed).map fun r => (g (.s (.handle r)), K.note (.s (.handle r)) (g (.s (.handle r)))) := rfl
theorem run_side_bind {α : Type} (z : Low ρ W) (f : z.Ans → U ρ W α) (t : BS ρ W) :
    run C' g j (side z >>= f) t = run C' g j (f (low g j z)) t := PMF.pure_bind (low g j z, t) fun r => run C' g j (f r.1) r.2
theorem strip_new {k k' : Link ρ W} (h : strip k' = strip k) (u) : strip { k' with offer := u } = strip { k with offer := u } :=
  Prod.ext rfl (congrArg Prod.snd h :)
theorem asked_offer (i l free) : Asked C' g j i l free .offer := by
  intro s a t G E k F F' live tie _ _ _ le
  simp only [step, request]
  split_ifs
  · rw [ks_bind, ks_offer, run_bind, run_sample, PMF.bind_map, PMF.bind_map, avg_bind, avg_bind]
    refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le ?_
    simp only [comp_def]; erw [run_side_bind, run_pure, avg_pure]
    refine le _ _ _ _ fun _ => ?_
    exact tie.more i l [.offer] (strip_new (tie.links _) _) rfl rfl rfl fun _ => id
  · exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l [] (tie.links _) rfl rfl rfl fun _ => id).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
theorem run_blank (n : ℕ) {t : BS ρ W} : run C' g j (blank side n) t = (fixed g (blank call n)).map (·, t) := by
  simp only [blank, run_bind, run_sample, fixed_bind, PMF.bind_map, PMF.map_bind, comp_def]
  refine (congrArg _ (funext fun x => ?_)).trans (congrArg (PMF.bind · _) (PMF.bind_pure _).symm)
  cases x with
  | none => exact (PMF.pure_map (·, t) none).symm
  | some x =>
    erw [run_side_bind]
    simp only [Option.elim, run_bind, run_sample, PMF.bind_map, comp_def, run_pure]
    show _ = PMF.map _ ((unif _).bind fun _ => PMF.pure _)
    simp only [PMF.map_bind, PMF.pure_map]; rfl
theorem asked_commit (i l free u salt) : Asked C' g j i l free (.commit u salt) := by
  intro s a t G E k F F' live tie _ _ _ le
  simp only [step, request, strip_offer (tie.links _), tie.log]
  split_ifs
  · rw [ks_bind, ks_up, run_bind, run_blank, PMF.bind_map, PMF.bind_map, avg_bind, avg_bind]
    refine Share.avg_le_avg _ fun x _ => ?_
    cases x with
    | none => exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l [.commit]
        (strip_new (tie.links _) none) rfl rfl rfl fun _ => id).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
    | some b =>
      refine (avg_bind ..).trans_le (le_of_le_of_eq ?_ (avg_bind ..).symm)
      refine Share.avg_le_avg _ fun r _ => (avg_pure ..).trans_le ?_
      refine le_of_le_of_eq ?_ (congrArg (avg · _) (run_side_bind (.s (.handle r)) _ t)).symm
      erw [run_pure, avg_pure]
      refine le _ _ _ _ fun _ => ?_
      exact tie.more i l [.offer, .commit] rfl rfl rfl rfl fun _ => id
  · exact (avg_pure ..).trans_le ((le _ _ _ _ fun _ => tie.more i l [] (tie.links _) rfl rfl rfl fun _ => id).trans (le_of_eq_of_le (by rfl) (avg_pure (_, t) _).ge))
end Rime.BoundSessions.Share.Box
