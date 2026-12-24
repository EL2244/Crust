import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVal
import Rime.Proof.OpenSessions.RenewDefs
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Sess.Renew
open Classical Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {Z α : Type} {V : Z → Type} (C' : PieceSet (setting ℓ W))

abbrev Links (ℓ : Line) (W : World ℓ.n) := Parties ℓ × ℕ × ℕ → Link ℓ W
def put (s : State ℓ W) (f : Links ℓ W) : State ℓ W := { s with links := f }
def Fine (A : Mat) (s : State ℓ W) : Prop := s.A = A ∧ ∀ g ∈ s.group, g.A = A
theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask x k ih => exact ih _ (h _)
theorem answer_put (m : Sim ℓ W V) (x : Dealt.Call (Sig ℓ W)) (hx : ∀ i l b y, x ≠ .request i l b y) (s : State ℓ W) (f : Links ℓ W) :
    answer m C' x (put s f) = (fun r => (r.1, put r.2 f)) <$> answer m C' x s := by
  obtain ⟨rho, A, ks, vs, star, img, shares, lost, group, links, log, kept⟩ := s
  show answer m C' x ⟨rho, A, ks, vs, star, img, shares, lost, group, f, log, kept⟩ = _
  cases x with
  | s x => simp only [answer, Functor.map_map]; rfl
  | f y => simp only [answer, Functor.map_map]; rfl
  | tries => dsimp only [answer]; split_ifs <;> [(simp only [Functor.map_map]; rfl); rfl]
  | deal im => rcases star with _ | _ | x <;> rcases img with _ | img <;> first | rfl | (simp only [answer, Functor.map_map]; rfl)
  | load i E k =>
    rcases star with _ | _ | x <;> rcases img with _ | img <;> try rfl
    have i {c : Prop} {d : Decidable c} {p p' r r' : Prog Z V (Bool × State ℓ W)} {φ : Bool × State ℓ W → Bool × State ℓ W}
      (hp : p = φ <$> r) (hp' : p' = φ <$> r') : (if c then p else p') = φ <$> if c then r else r' := by split <;> assumption
    refine i (i ?_ rfl) rfl
    refine .trans (congrArg _ (funext fun ok => ?_)) (_root_.map_bind ..).symm
    refine congrArg pure (.trans ?_ (apply_ite (fun r : Bool × State ℓ W => (r.1, put r.2 f)) _ _ _).symm); rfl
  | name gid vs' => rcases img with _ | img <;> [rfl; (dsimp only [answer]; split_ifs <;> rfl)]
  | request i l b y => exact (hx i l b y rfl).elim
theorem answer_fine (m : Sim ℓ W V) (x : Dealt.Call (Sig ℓ W)) (hx : ∀ i l b y, x ≠ .request i l b y) {A : Mat} {s : State ℓ W}
    (h : Fine A s) : Leaves (fun r => Fine A r.2) (answer m C' x s) := by
  cases x with
  | s x => exact leaves_map _ fun _ => h
  | f y => exact leaves_map _ fun _ => h
  | tries => simp only [answer]; split <;> [exact leaves_map _ fun _ => h; exact h]
  | deal img => simp only [answer]; split <;> [exact leaves_map _ fun _ => h; exact h]
  | load i E k =>
    have i {c : Prop} {d : Decidable c} {p p' : Prog Z V (Bool × State ℓ W)} (hp : Leaves (fun r => Fine A r.2) p)
      (hp' : Leaves (fun r => Fine A r.2) p') : Leaves (fun r => Fine A r.2) (if c then p else p') := by split <;> assumption
    obtain ⟨rho, A', ks, vs, star, img, shares, lost, group, links, log, kept⟩ := s
    rcases star with _ | _ | x <;> rcases img with _ | img <;> try exact h
    refine i (i (leaves_bind (leaves_true _) fun ok _ => ?_) h) h
    show Fine A (Prod.snd (ite _ _ _)); split <;> exact h
  | name gid vs =>
    show Fine A _
    split
    · split
      · exact ⟨h.1, fun g hg => by cases hg; exact h.1⟩
      · exact h
    · exact h
  | request i l b y => exact (hx i l b y rfl).elim
variable (b : (x : Pt ℓ W) → Prog Z V x.Ans) (f : Bytes → Prog Z V Out)
theorem answer_same (x : Dealt.Call (Sig ℓ W)) (hx : ∀ i l b y, x ≠ .request i l b y) :
    answer (renewed b f) C' x = answer (written b f) C' x := by
  cases x with
  | request i l b y => exact (hx i l b y rfl).elim
  | _ => rfl
abbrev laws' (A : Mat) (left : Bool) (l : Parties ℓ × ℕ × ℕ) : Link ℓ W → PMF (Link ℓ W) := linkLaw C' A l.1 left
def next (s : State ℓ W) (i : Parties ℓ) {x : Req ℓ W} (y : Gave x) : State ℓ W :=
  { s with log := y.2.1.map (i, ·) ++ s.log, lost := s.lost || y.2.2.1, kept := y.2.2.2 }
def roomOf (s : State ℓ W) (grp : Group (setting ℓ W)) (free : Bool) : Room :=
  let r := room (G := setting ℓ W) (s.log.map (grp.gid, ·)) grp.gid; { r with offer := free && r.offer }
theorem answer_none (m : Sim ℓ W V) {s : State ℓ W} {i l free y} (h : s.group = none ∨ s.shares i = none) (t : Links ℓ W) :
    answer m C' (.request i l free y) (put s t) = pure ((none, []), put s t) := by
  dsimp only [answer, put]
  rcases h with h | h <;> rw [h]
  cases s.group <;> rfl
theorem answer_some (m : Sim ℓ W V) {s : State ℓ W} {i l free y grp E} (h : s.group = some grp) (h' : s.shares i = some E) (t : Links ℓ W) :
    answer m C' (.request i l free y) (put s t) = (fun r => ((r.1.1.1, r.1.1.2.2),
      put (next s i (r.1.1.1, r.1.1.2.2, r.1.2, r.2)) (update t (i, l) r.1.1.2.1))) <$>
      step m C' grp ⟨i, s.ks i, E⟩ (roomOf s grp free) y (t (i, l)) s.kept := by
  obtain ⟨rho, A, ks, vs, star, img, shares, lost, group, links, log, kept⟩ := s
  cases h
  dsimp only [answer, put] at h' ⊢
  rw [h']; rfl
theorem order (keeps : ∀ x, Keeps C' x) (g : (z : Z) → V z) (fin : α → State ℓ W → ℝ≥0∞) (hfin : ∀ a s f, fin a (put s f) = fin a s)
    (A : Mat) (p : Prog (Dealt.Call (Sig ℓ W)) (Replies ℓ W) α) : ∀ (s : State ℓ W) (L : List _) (u u' : Links ℓ W), L.Nodup →
    (∀ l ∉ L, u' l = ⟨none, none⟩) → (∀ l, Like C' l.1 (u l) (u' l)) → Fine A s →
    mean (spread (laws' C' A true) L u) (fun t => val (fun x s => fixed g (answer (written b f) C' x s)) fin p (put s t)) ≤
      mean (spread (laws' C' A false) L u') fun t => val (fun x s => fixed g (answer (renewed b f) C' x s)) fin p (put s t) := by
  induction p with
  | ret a => intro s L u u' _ _ _ _; simp only [val_ret, hfin, mean_const, le_refl]
  | draw q k ih =>
    intro s L u u' h1 h2 h3 h4
    simp only [val_draw, avg_eq_mean]
    rw [mean_comm, mean_comm (spread _ L u')]
    exact mean_mono _ fun c _ => ih c s L u u' h1 h2 h3 h4
  | ask x k ih =>
    intro s L u u' h1 h2 h3 h4
    simp only [val_ask, avg_eq_mean]
    by_cases hx : ∀ i l b y, x ≠ .request i l b y
    · simp only [answer_same C' b f x hx, answer_put C' _ x hx, fixed_map, mean_map]
      rw [mean_comm, mean_comm (spread _ L u')]
      exact mean_mono _ fun r hr => ih r.1 r.2 L u u' h1 h2 h3 (fixed_leaves g (answer_fine C' _ x hx h4) r hr)
    obtain ⟨i, l, free, y, rfl⟩ : ∃ i l b y, x = .request i l b y := by push Not at hx; exact hx
    rcases hg : s.group with _ | grp
    · simp only [answer_none C' _ (.inl hg), fixed_pure, mean_pure]; exact ih _ s L u u' h1 h2 h3 h4
    rcases hE : s.shares i with _ | E
    · simp only [answer_none C' _ (.inr hE), fixed_pure, mean_pure]; exact ih _ s L u u' h1 h2 h3 h4
    obtain rfl : grp.A = A := h4.2 grp hg
    obtain ⟨L', n, h5, h6, h7⟩ := rest_of (β := Link ℓ W) (i, l) h1
    have e (m : Sim ℓ W V) (left : Bool) (v : Links ℓ W) (hv : (i, l) ∉ L → v (i, l) = ⟨none, none⟩)
        (F : Replies ℓ W (.request i l free y) × State ℓ W → ℝ≥0∞) :
        mean (spread (laws' C' grp.A left) L v) (fun t => mean (fixed g (answer m C' (.request i l free y) (put s t))) F) =
        mean (linkLaw C' grp.A i left (v (i, l))) (after C' g m grp ⟨i, s.ks i, E⟩ (roomOf s grp free) y s.kept fun r t =>
          mean (spread (laws' C' grp.A left) L' v) fun t' => F ((r.1, r.2.1), put (next s i r) (update t' (i, l) t))) := by
      rw [h7 _ v fun n => by rw [hv n]; exact linkLaw_empty ..]
      refine congrArg _ (funext fun t => ?_)
      simp only [answer_some C' m hg hE, fixed_map, mean_map, update_self, update_idem, after]
      exact mean_comm ..
    rw [e _ true u fun n => ?_, e _ false u' (h2 _)]
    · refine keeps y Z V g b f grp ⟨i, s.ks i, E⟩ _ _ _ _ _ _ (h3 (i, l)) fun r t t' ht => ?_
      have := ih (r.1, r.2.1) (next s i r) ((i, l) :: L') (update u (i, l) t) (update u' (i, l) t')
        (List.nodup_cons.2 ⟨n, h5⟩) (fun m hm => ?_) (fun m => ?_) h4
      · simpa only [spread_cons, spread_update _ n, update_self, update_idem] using this
      · have hm := List.mem_cons.not.1 hm
        rw [update_of_ne fun e => hm (.inl e)]
        exact h2 m (h6 m (fun e => hm (.inr e)) fun e => hm (.inl e))
      · by_cases e : m = (i, l)
        · subst e; simpa only [update_self] using ht
        · simpa only [update_of_ne e] using h3 m
    · obtain ⟨e1, e2⟩ := h3 (i, l)
      rw [h2 _ n] at e1 e2
      rcases e2 with e2 | ⟨_, _, _, _, _, e2, _⟩
      · exact (show u (i, l) = ⟨(u (i, l)).offer, (u (i, l)).other⟩ from rfl).trans (by rw [e1, e2])
      · cases e2
instance : ∀ z, Countable (Low ℓ W z)
  | .inl _ => inferInstanceAs (Countable Out)
  | .inr (.pad ..) => inferInstanceAs (Countable (Wraps ℓ))
  | .inr (.h x) => by cases x <;> exact Finite.to_countable
theorem renews_of (keeps : ∀ x, Keeps C' x) (c : Win) (B : Player ℓ W) :
    (Sess.late C' true c (sharp c)).chance B ≤ (lazily C' c (sharp c)).chance B := by
  unfold Sess.late lazily low gameBy
  rw [chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (lazy_le _ _ (play first (answer (renewed (base true) fips) C') (ending (renewed (base true) fips) c (sharp c)) B)
    (pure false) 1 0 fun g => ?_).trans_eq (by simp [lazy_pure])
  rw [play, play, fixed_bind, fixed_bind, bind_true, bind_true]
  simp only [fixed_run, one_mul, add_zero]
  refine (avg_le_avg fun y hy => ?_).trans le_self_add
  have h : Fine y.2.A y.2 ∧ y.2.links = fun _ => ⟨none, none⟩ :=
    fixed_leaves g (P := fun y : Input ℓ W × State ℓ W => Fine y.2.A y.2 ∧ y.2.links = fun _ => ⟨none, none⟩)
      (p := first) (fun _ _ _ => ⟨⟨rfl, fun _ hg => by cases hg⟩, rfl⟩) y hy
  have := order C' (base true) fips keeps g
    (fun a s => fixed g (ending (written (base true) fips) c (sharp c) a s) true) (fun _ _ _ => rfl) y.2.A (B y.1) y.2 []
    y.2.links y.2.links List.nodup_nil (fun l _ => congrFun h.2 l) (fun l => like_refl ..) h.1
  simp only [spread, mean_pure] at this
  exact this
end Rime.Sess.Renew
