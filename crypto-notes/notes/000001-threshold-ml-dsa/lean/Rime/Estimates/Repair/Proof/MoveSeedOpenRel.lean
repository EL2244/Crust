import Rime.Estimates.Repair.Proof.MoveSeedOpenQuiet
open Common.Hop Rime.Estimates.Repair.Still.Keygen
noncomputable section
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell Low priv answer₁ base)
variable {G : Setting} {T : Signer G} {α β ι : Type}
abbrev Tab3 (T : Signer G) := (z : Z3 T) → V3 T z
theorem fixed_route {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (g : (z : Z) → V z) {r : (z : Z') → Prog Z V (V' z)}
    (hr : ∀ z, NoDraw (r z)) (p : Prog Z' V' α) : fixed g (p.via r) = fixed (fun z => Hop.eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [fixed_eval g (hr z)]; exact (PMF.pure_bind ..).trans (ih _))
variable (g : Tab3 T)

def ora (z : Ora T) : z.Ans := g (.inr (.inl z))
def atSeat (i : Party G) (z : Ora T) : z.Ans := Hop.eval g (second (V₀ := Spot.Ans) (priv i z))
def atText (h : Home G) : (z : Ora T) → z.Ans
  | .h (.mend _ gid x) => g (.inl (.mend h gid x))
  | .h (.identity _) => g (.inl (.fresh (h.getRight?.getD 0) .host))
  | .h (.run _ V r) => g (.inl (.fresh (h.getRight?.getD 0) (.run V r)))
  | z => ora g z
theorem atSeat_free (i : Party G) (z : Ora T) (h : Free z) : atSeat g i z = ora g z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
theorem atText_free (k : Home G) (z : Ora T) (h : Free z) : atText g k z = ora g z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
section
variable [M : Caps]
def atHome (h : Home G) (z : Ora T) : z.Ans := Hop.eval g (route3 h z)
theorem atHome_free (k : Home G) (z : Ora T) (h : Free z) : atHome g k z = ora g z := by
  unfold atHome route3; rcases hand k with _ | a <;> rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
theorem atHome_seat (i : Party G) (z : Ora T) (h : NoMend z) : atHome g (.inl i) z = atSeat g i z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | rfl | exact h.elim
theorem atHome_mend {h : Home G} (ok : (hand h).isSome) (k : Key) (gid : Dig) (x : Mend G) :
    atHome g h (.h (.mend k gid x)) = g (.inl (.mend h gid x)) := by
  rcases h with i | n
  · rfl
  · have l : n < M.devices := by by_contra l; simp [hand, l] at ok
    simp only [atHome, route3, hand, l, dif_pos]; rfl
section
variable {n : ℕ} (l : n < M.devices) (k : Key)
include l
theorem atHome_host : atHome g (.inr n) (.h (.identity k)) = g (.inl (.fresh n .host)) := by
  simp only [atHome, route3, hand, l, dif_pos]; rfl
theorem atHome_run (V : Dig) (r : Key) : atHome g (.inr n) (.h (.run k V r)) = g (.inl (.fresh n (.run V r))) := by
  simp only [atHome, route3, hand, l, dif_pos]; rfl
theorem atHome_mac (gid : Dig) (j : ℕ) (x : Bytes) : atHome g (.inr n) (.h (.mac k gid j x)) = g (.inl (.fresh n (.mac gid j x))) := by
  simp only [atHome, route3, hand, l, dif_pos]; rfl
theorem atHome_box (m : Dig) : atHome g (.inr n) (.h (.box k m)) = g (.inl (.fresh n (.box m))) := by
  simp only [atHome, route3, hand, l, dif_pos]; rfl
end
theorem hand_new {n : ℕ} (l : n < M.devices) : (hand (G := G) (.inr n)).isSome := by simp [hand, l]
theorem calm_route3 (h : Home G) (z : Ora T) : Calm False Any (route3 h z) := by
  unfold route3; rcases hand h with _ | i | n
  all_goals rcases z with x | _ | _ | _ <;> (try cases x) <;> (try rename_i u; cases u) <;> exact calm_call trivial
end

def go (p : Mid T α) (u : Still.State T) : α × Still.State T := Hop.eval g (p.serve down u)
variable (u : Still.State T)
theorem go_pure (a : α) : go g (pure a) u = (a, u) := rfl
theorem go_bind (p : Mid T α) (f : α → Mid T β) : go g (p >>= f) u = go g (f (go g p u).1) (go g p u).2 := by
  unfold go; rw [Keygen.serve_bind', eval_bind]
theorem go_map (f : α → β) (p : Mid T α) : go g (f <$> p) u = (f (go g p u).1, (go g p u).2) := go_bind g u p _
theorem go_side (z : Spot G) : @go _ _ (no_index _) g (side z) u = (g (.inl z), u) := rfl
theorem go_spare (n : ℕ) (o : Option ℕ) (q : Party G) : @go _ _ (no_index _) g (below (.spare n o q)) u = (u.spared True n o q, u) := rfl
theorem go_text (h : Home G) (p : Y T α) : go g (text h p) u = (Hop.eval (atText g h) p.run, u) := by
  unfold text
  induction p.run with
  | ret a => rfl
  | draw q k ih => exact ih _
  | ask z k ih =>
    have e : go g (route h z) u = (atText g h z, u) := by rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
    exact (go_bind g u (route h z) _).trans (by rw [e]; exact ih _)
theorem go_mapM (l : List ι) {f : ι → Mid T α} {v : ι → α} (h : ∀ i, go g (f i) u = (v i, u)) : go g (l.mapM f) u = (l.map v, u) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons, go_bind, h, ih, go_pure, List.map_cons]
theorem below_still {x : Still.Call T} (h : ∀ n o q, x ≠ .spare n o q) (o : x.isOra = false) : (below x : Mid T _).serve down u =
    (Still.answer x u).via fun z => second (V₀ := Spot.Ans) (priv (partyOf u x) z) := by
  rw [below_serve, openHost_other h, answer₁, o]; exact Keygen.via_via ..
theorem go_still {x : Still.Call T} (h : ∀ n o q, x ≠ .spare n o q) (o : x.isOra = false) :
    @go _ _ (no_index _) g (below x) u = Hop.eval (atSeat g (partyOf u x)) (Still.answer x u) := by
  rw [go, below_still u h o, eval_via]; rfl
theorem fixed_still {x : Still.Call T} (h : ∀ n o q, x ≠ .spare n o q) (o : x.isOra = false) :
    fixed g ((below x : Mid T _).serve down u) = fixed (atSeat g (partyOf u x)) (Still.answer x u) := by
  rw [below_still u h o]; exact fixed_route g (fun z => noDraw_via (calm_priv _ z).noDraw fun _ => noDraw_call _) _

variable [M : Caps]
structure Signs (a : List (Group G × Held G)) (h : List (Home G)) (k : ℕ × ℕ → T.Link) (b : List (ℕ × Home G × Dig × Party G))
    (a' : List (Group G × Held G)) (k' : ℕ × ℕ → T.Link) : Prop where
  (len : a.length = b.length) (len' : h.length = b.length)
  (same : ∀ (n : ℕ) (y : ℕ × Home G × Dig × Party G), b[n]? = some y → ∃ x, a[n]? = some x ∧ h[n]? = some y.2.1 ∧ a'[y.1]? = some x ∧ y.2.2 = (x.1.gid, x.2.i) ∧
    (hand y.2.1).isSome ∧ ∀ l, k' (y.1, l) = k (n, l))
  (apart : ∀ (n n' : ℕ) (y y' : ℕ × Home G × Dig × Party G), b[n]? = some y → b[n']? = some y' → y.1 = y'.1 → n = n')
  (fresh : ∀ n l, a.length ≤ n → k (n, l) = T.empty) (fresh' : ∀ n l, a'.length ≤ n → k' (n, l) = T.empty)
structure Tie (s : State T) (o : Over G) (u : Still.State T) : Prop where
  (live : o.lost = false) (seed : u.seed = 0) (vk : o.vk = s.vk) (vk' : u.vk = s.vk)
  (params : o.params = s.description) (params' : u.description = s.description) (away : o.away = s.away) (away' : u.away ⊆ s.away)
  (insts : u.runs = s.runs) (log : u.log = s.log) (count : o.count = u.signers.length)
  (pairs : o.pairs = s.pairs) (takes : o.takes = s.takes) (gifts : o.gifts = s.gifts)
  (shown : s.shown = o.shown.map fun y => (y.1, y.2.1, y.2.2.1))
  (signs : Signs s.signers s.homes s.links o.signers u.signers u.links)
theorem tie_of {s : State T} {o : Over G} {u : Still.State T} (away' : u.away ⊆ s.away)
    (signs : Signs s.signers s.homes s.links o.signers u.signers u.links) (count : o.count = u.signers.length := by rfl)
    (live : o.lost = false := by rfl) (seed : u.seed = 0 := by rfl) (vk : o.vk = s.vk := by rfl) (vk' : u.vk = s.vk := by rfl)
    (params : o.params = s.description := by rfl) (params' : u.description = s.description := by rfl) (away : o.away = s.away := by rfl)
    (insts : u.runs = s.runs := by rfl) (log : u.log = s.log := by rfl) (pairs : o.pairs = s.pairs := by rfl)
    (takes : o.takes = s.takes := by rfl) (gifts : o.gifts = s.gifts := by rfl)
    (shown : s.shown = o.shown.map fun y => (y.1, y.2.1, y.2.2.1) := by rfl) : Tie s o u :=
  ⟨live, seed, vk, vk', params, params', away, away', insts, log, count, pairs, takes, gifts, shown, signs⟩
theorem Tie.ind {P : State T → Over G → Still.State T → Prop}
    (h : ∀ seed vk params away insts a k log more h pairs gifts takes b (shown : List (Dig × Party G × G.W.kem.EK × ℕ)) sent lids made
      near far away' a' k', away' ⊆ away → Signs a h k b a' k' →
      P ⟨seed, vk, params, away, insts, a, k, log, more, h, pairs, shown.map fun y => (y.1, y.2.1, y.2.2.1), gifts, takes⟩
        ⟨vk, params, away, a'.length, b, pairs, shown, gifts, takes, sent, lids, made, near, far, false⟩
        ⟨0, vk, params, away', insts, a', k', log⟩) : ∀ s o u, Tie s o u → P s o u := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩
    ⟨h1, h2, h3, h4, h5, h6, h7, ha, h8, h9, h10, h11, h12, h13, h14, hs⟩
  dsimp only at *
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hs
section
variable {a a' : List (Group G × Held G)} {h : List (Home G)} {k k' : ℕ × ℕ → T.Link} {b : List (ℕ × Home G × Dig × Party G)}
theorem Signs.extra (s : Signs a h k b a' k') (l : List (Group G × Held G)) : Signs a h k b (a' ++ l) k' :=
  { s with
    same := fun n y e => let ⟨x, h1, h2, h3, h4⟩ := s.same n y e
      ⟨x, h1, h2, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1, h3], h4⟩
    fresh' := fun n l' e => s.fresh' n l' (by rw [List.length_append] at e; omega) }
theorem Signs.join (s : Signs a h k b a' k') (x : Group G × Held G) {home : Home G} (ok : (hand home).isSome) :
    Signs (a ++ [x]) (h ++ [home]) k (b ++ [(a'.length, home, x.1.gid, x.2.i)]) (a' ++ [x]) k' := by
  have cases {n y} (e : (b ++ [(a'.length, home, x.1.gid, x.2.i)])[n]? = some y) :
      (b[n]? = some y ∧ n < b.length ∧ y.1 < a'.length) ∨ (n = b.length ∧ y = (a'.length, home, x.1.gid, x.2.i)) := by
    by_cases l : n < b.length
    · rw [List.getElem?_append_left l] at e
      obtain ⟨_, _, _, h3, _⟩ := s.same n y e
      exact .inl ⟨e, l, (List.getElem?_eq_some_iff.1 h3).1⟩
    · have := (List.getElem?_eq_some_iff.1 e).1
      obtain rfl : n = b.length := by rw [List.length_append, List.length_singleton] at this; omega
      rw [List.getElem?_concat_length] at e; exact .inr ⟨rfl, (Option.some.inj e).symm⟩
  refine ⟨by simp [s.len], by simp [s.len'], fun n y e => ?_, fun n n' y y' e e' i => ?_,
    fun n l e => s.fresh n l (by rw [List.length_append] at e; omega), (s.extra [x]).fresh'⟩
  · obtain ⟨e, l, _⟩ | ⟨rfl, rfl⟩ := cases e
    · obtain ⟨x', h1, h2, h3⟩ := (s.extra [x]).same n y e
      exact ⟨x', by rw [List.getElem?_append_left (s.len ▸ l), h1], by rw [List.getElem?_append_left (s.len' ▸ l), h2], h3⟩
    · exact ⟨x, by rw [← s.len, List.getElem?_concat_length], by rw [← s.len', List.getElem?_concat_length],
        List.getElem?_concat_length, rfl, ok, fun l => (s.fresh' _ l le_rfl).trans (s.fresh _ l s.len.le).symm⟩
  · obtain ⟨e, _, l⟩ | ⟨rfl, rfl⟩ := cases e <;> obtain ⟨e', _, l'⟩ | ⟨rfl, rfl⟩ := cases e'
    exacts [s.apart n n' y y' e e' i, absurd i l.ne, absurd i.symm l'.ne, rfl]
theorem Signs.link (s : Signs a h k b a' k') {n : ℕ} {y} (e : b[n]? = some y) (l : ℕ) (v : T.Link) :
    Signs a h (update k (n, l) v) b a' (update k' (y.1, l) v) := by
  obtain ⟨_, h1, _, h3, _⟩ := s.same n y e
  have l1 := (List.getElem?_eq_some_iff.1 h1).1
  have l3 := (List.getElem?_eq_some_iff.1 h3).1
  refine ⟨s.len, s.len', fun n' y' e' => ?_, s.apart, fun n' l' i => ?_, fun n' l' i => ?_⟩
  · obtain ⟨x, h1, h2, h3, h4, h5, h6⟩ := s.same n' y' e'
    refine ⟨x, h1, h2, h3, h4, h5, fun l' => ?_⟩
    by_cases c : (n', l') = (n, l)
    · cases c; cases e.symm.trans e'; simp
    · rw [update_of_ne c, update_of_ne, h6]
      intro c'; exact c (Prod.ext (s.apart n' n y' y e' e (Prod.ext_iff.1 c').1) (Prod.ext_iff.1 c').2)
  · rw [update_of_ne (by intro c; cases c; omega), s.fresh n' l' i]
  · rw [update_of_ne (by intro c; cases c; omega), s.fresh' n' l' i]
theorem Signs.none (s : Signs a h k b a' k') {n : ℕ} (e : b[n]? = Option.none) : a[n]? = Option.none := by
  rw [List.getElem?_eq_none_iff] at *; exact s.len ▸ e
end
def left (x : Call T) (s : State T) : Prog (Z3 T) (V3 T) (x.Reply × State T) :=
  (answer x (prep x s)).via (if x.isOra then base3 else route3 (homeOf s x))
theorem prep_seat {x : Call T} (o : x.isOra = false) (s : State T) : prep x s = seat zero s := by
  cases x <;> first | rfl | cases o
def right (x : Call T) (t : Over G × Still.State T) : Prog (Z3 T) (V3 T) (x.Reply × Over G × Still.State T) :=
  Law.nest (moves 0 T).host down x t
def Joint (P : PMF (α × State T)) (P' : PMF (α × Over G × Still.State T)) : Prop :=
  ∃ (β : Type) (μ : PMF β) (f : β → α × State T) (f' : β → α × Over G × Still.State T), P = μ.map f ∧ P' = μ.map f' ∧
    ∀ b, (f b).1 = (f' b).1 ∧ Tie (f b).2 (f' b).2.1 (f' b).2.2
def Steps (x : Call T) : Prop := ∀ (g : Tab3 T) s o u, Tie s o u → Joint (fixed g (left x s)) (fixed g (right x (o, u)))
def Meet (a : α × State T) (b : (α × Over G) × Still.State T) : Prop := a.1 = b.1.1 ∧ Tie a.2 b.1.2 b.2
def Evals (x : Call T) : Prop := ∀ (g : Tab3 T) s o u, Tie s o u → s.seed = 0 →
  Meet (Hop.eval (atHome g (homeOf s x)) (answer x s)) (go g (act 0 x o) u)
theorem Tie.zero {s : State T} {o u} (t : Tie s o u) : Tie (seat Seed.zero s) o u := { t with }
omit M in
theorem homeOf_seat (k : Home G → Key) (s : State T) (x : Call T) : homeOf (seat k s) x = homeOf s x := by cases x <;> rfl
theorem right_live {o : Over G} (h : o.lost = false) (x : Call T) (u : Still.State T) :
    right x (o, u) = (fun r => (r.1.1, r.1.2, r.2)) <$> (act 0 x o).serve down u := host_live h x u
theorem steps_of_meet {x : Call T} (h : Mute x) (e : ∀ (g : Tab3 T) s o u, Tie s o u → Meet (Hop.eval g (left x s)) (go g (act 0 x o) u)) :
    Steps x := by
  intro g s o u t
  have l : Calm False Any (left x s) := calm_via (calm_answer x _ h) fun z _ => by
    split_ifs
    exacts [calm_call trivial, calm_route3 ..]
  have r : Calm False Any ((act 0 x o).serve down u) := calm_serve (calm_act 0 o x h) calm_down u
  refine ⟨Unit, .pure (), fun _ => Hop.eval g (left x s), fun _ => ((go g (act 0 x o) u).1.1, (go g (act 0 x o) u).1.2, (go g (act 0 x o) u).2),
    ?_, ?_, fun _ => e g s o u t⟩
  · rw [fixed_eval g l.noDraw, PMF.pure_map]
  · rw [right_live t.live, fixed_map, fixed_eval g r.noDraw, PMF.pure_map, PMF.pure_map]; rfl
theorem steps_of_evals {x : Call T} (h : Mute x) (o : x.isOra = false) (e : Evals x) : Steps x := steps_of_meet h fun g s a u t => by
  have := e g (seat zero s) a u t.zero rfl
  rw [homeOf_seat] at this
  rw [left, o, prep_seat o, eval_via]; exact this
theorem fixed_left {x : Call T} (o : x.isOra = false) (s : State T) :
    fixed g (left x s) = fixed (atHome g (homeOf s x)) (answer x (seat zero s)) := by
  rw [left, o, prep_seat o]; exact fixed_route g (fun z => (calm_route3 _ z).noDraw) _
end Rime.Estimates.Repair.Moves.Seed.Open
