import Twins.ToyFourTwinsRuns
import Twins.ProgrammedGameHop
/-! The branch has content: a false root is proved on the branch, wrapped, accepted, and unfolds to the stop. -/
open Classical
noncomputable section
namespace LazyTwins
section
variable {T : Ty} {S : Sys T} {Sl α : Type} {N : ℕ} {ω : _root_.Fin N → Sl} {m : T.C → Option T.M} {P : Prog T.C T.V α}
  {k : α → SG T Sl N} {n : ℕ}
/-- a program as open calls; a marked cell opens an attempt -/
def SG.lift (m : T.C → Option T.M) (k : α → SG T Sl N) : Prog T.C T.V α → SG T Sl N
  | .ret a => k a
  | .fail => .stop
  | .call c f => (m c).elim id .ask (.call c fun v => lift m k (f v))
def SG.Safe (φ : List T.M → T.C → Prop) : SG T Sl N → List T.M → Prop
  | .stop, _ => True
  | .call c k, r => φ r c ∧ ∀ v, (k v).Safe φ r
  | .ask y k, r => k.Safe φ (y :: r)
  | .hide f k, r => (∀ s, φ r (f s)) ∧ ∀ v, (k v).Safe φ r
  | .shw _ k, r => ∀ s, (k s).Safe φ r
theorem SG.tagged (G : SG T Sl N) (n) : G.Tagged (fun _ => ()) (fun _ => ()) n := by
  induction G generalizing n <;> simp [SG.Tagged, *]
namespace Sys
theorem SoundBoth.sound {b : Com T} (H : S.SoundBoth b) (c : ∀ i, ¬ b.com i) : S.Sound :=
  ⟨H.toBase, H.norec, fun s lam R t v0 h l g d e x n => by
    obtain ⟨r, g1, g2⟩ := Option.map_eq_some_iff.1 g
    exact H.HHashed s lam R t v0 h (c _) ⟨l, by rw [g1, ← (Prod.mk.inj g2).1]; rfl, d, x, n⟩
      (by rw [g1, ← (Prod.mk.inj g2).2]; rfl) e⟩
theorem lift_salted [Fintype Sl] {η q} (t : TotJoint P n) (h : ∀ x l q', q ≤ q' → S.Salted η (k x) l q') (l q')
    (e : q + n ≤ q') : S.Salted η (.lift m k P) l q' := by
  induction t generalizing l q' with
  | ret => exact h _ _ _ (by omega)
  | @call c _ _ _ ih =>
    cases x : m c <;> simp only [SG.lift, x, Option.elim, id, Salted] <;> split_ifs
    all_goals first | exact fun v => ih v _ _ (by omega) | exact ⟨by omega, fun v => ih v _ _ (by omega)⟩
theorem lift_run {B s s'} (t : TotJoint P n) (h : run B (S.play ω (.lift m k P) s) = some s') : ∃ x s1,
    run B (S.play ω (k x) s1) = some s' ∧ s.pb.Hs ⊆ s1.pb.Hs ∧ ∀ B', (∀ p ∈ s1.pb.Hs, B' p.1 = some p.2) → run B' P = some x := by
  induction t generalizing s with
  | ret => exact ⟨_, s, h, fun _ => id, fun _ _ => rfl⟩
  | @call c _ _ _ ih =>
    cases x : m c <;> simp only [SG.lift, x, Option.elim, id, play, run_call, Option.bind_eq_some_iff] at h
    all_goals
      obtain ⟨v, -, h⟩ := h
      obtain ⟨y, s1, a, b, d⟩ := ih v h
      exact ⟨y, s1, a, fun _ i => b (List.mem_cons_of_mem _ i), fun B' e => by
        simp [e (c, v) (b List.mem_cons_self), d B' e]⟩
theorem adv_safe {φ B} {G : SG T Sl N} {s : St T N} (h : G.Safe φ s.pb.rq) :
    (S.adv ω B G s).1.Safe φ (S.adv ω B G s).2.pb.rq := by
  induction G generalizing s with
  | stop => trivial
  | call c k ih => cases e : B c <;> simp only [adv, e]; exacts [h, ih _ (h.2 _)]
  | ask r k ih => exact ih (s := sask s r) h
  | hide f k ih =>
    by_cases n : s.pb.n < N
    · cases e : B (f (ω ⟨_, n⟩)) <;> simp only [adv, n, dite_true, e]; exacts [h, ih _ (h.2 _)]
    · simp only [adv, n, dite_false]; trivial
  | shw i k ih =>
    by_cases n : s.pb.lo ≤ i ∧ i < s.pb.n <;> simp only [adv, n, and_self, ite_true, ite_false]
    exacts [ih _ (s := sshw s i) (h _), trivial]
theorem safe_log {φ r ev E z v} {G : SG T Sl N} (h : G.Safe φ []) (x : Ends (S.play ω G (st0 [])) [] r E) (f : Free ev E)
    (i : (z, v) ∈ E) : φ (S.now ω G [] (older E z)).pb.rq z := by
  have := adv_safe (S := S) (ω := ω) (B := get (older E z)) (s := st0 []) h
  rcases (adv_run x f List.nil_suffix (older_suffix E z)).2 z v (older_cons (f.get i)) with ⟨k, g⟩ | ⟨f, k, t, g, rfl⟩ <;>
    rw [g] at this
  exacts [this.1, this.1 t]
end Sys
end
namespace Joint
open Sys
variable {K : Type} [Fintype K] [Inhabited K] {a : Par K}
def mk0 (c : Cell K) : Option (Msg K) := if c.1 = 0 ∧ c.2.1 = [0] then c.2.2.2 else none
/-- the challenger proves the root r on the branch (word y), with a hidden leaf; then the adversary wraps it -/
def simG (a : Par K) (r y y' : K) : SG (T K) K 1 :=
  .hide (fun s => (4, [2 * Fintype.equivFin K s + 3], [], none)) fun sb =>
    .lift mk0 (fun s => .lift (fun _ => none) (fun _ => .stop) (grow a sib 2 r y' [s] s.cl s.X)) (grow a (.ret sb) 1 r y [] [] [])
def brn (a : Par K) (_ : ℕ) (w : ℕ) : Prop := a.br (dc w : Tb K).2.1
theorem Inv.settled {D s} (c : ∀ i, ¬ a.cm i) (i : Inv a (get D) s) : (S a).AccBoth (b a) D (nd s.k) ∧ (S a).Settled D (nd s.k) := by
  obtain ⟨y, m, -⟩ := i.2.2.2.1
  refine ⟨accJoint_ok i.2.2.1 i.semi m, _, i.semi, fun l => ∃ y, (l, y) ∈ s.X, fun l ⟨x, m⟩ => ?_, y, m⟩
  obtain ⟨f, g⟩ := i.2.2.1 _ m
  exact ⟨_, (fit_hashed (c _) f).1, (fit_hashed (c _) f).2, g⟩
/-- off the branch a root is a value of F, or that of a stop -/
theorem unfSim_root (h : a.ln) {m : Marks (T K)} (e : m.brn = brn a) {E u} (x : (S a).UnfSim m E u) :
    (∃ y, a.F y = u.root) ∨ ∃ c, m.Stop E c ∧ c.root = u.root := by
  induction x with
  | stop s => exact .inr ⟨_, s, rfl⟩
  | @mk u W z f n _ ih =>
    have x : run _ (if _ then _ else _) = _ := f.app
    rw [if_neg fun q => n (e ▸ q.2)] at x
    unfold ap at x
    split at x
    · rw [if_pos h] at x; exact .inl ⟨_, Option.some.inj x⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj x ▸ ih c m
    · cases x
theorem simG_salted {r y y'} (t1 : ∀ sb, TotJoint (grow a (.ret sb) 1 r y [] [] [] : P (T K) _) 9)
    (t2 : ∀ s : St K, TotJoint (grow a sib 2 r y' [s] s.cl s.X : P (T K) _) 10) : (S a).Salted (1 / Fintype.card K) (simG a r y y') [] 20 := by
  refine ⟨fun s => ⟨_, _, cls_parse (parse_cell (keys (D := [])) (e := .leaf () _) rfl)⟩, fun c => ?_, by omega, fun sb =>
    lift_salted (q := 10) (t1 sb) (fun s l q e => lift_salted (q := 0) (t2 s) (fun _ _ _ _ => by simp only [Salted]) l q e) _ _ le_rfl⟩
  rw [dens]; gcongr
  exact_mod_cast Finset.card_le_one.2 fun x hx y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    simpa [Fin.val_inj] using hx.trans hy.symm
/-- **The stop is reached.** For any root r, but for a small chance the wrapped object is accepted on the public
log, is no stop itself, and unfolds. -/
theorem sim_reached (fd : a.fd) (c : ∀ i, ¬ a.cm i) (r) {y y'} (hy : a.br y) (hy' : ¬ a.br y') :
    avg (fun ω => pr ((S a).play ω (simG a r y y') (st0 [])) [] fun E =>
      let m := (S a).marks ω (simG a r y y') [] (brn a)
      ¬ ∃ u, (S a).AccBoth (b a) (m.pub E) u ∧ u.id = 2 ∧ u.root = r ∧ (S a).UnfSim m E u) ≤ 1320 / Fintype.card K := by
  have t1 : ∀ sb, TotJoint (grow a (.ret sb) 1 r y [] [] [] : P (T K) _) 9 := fun _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  have t2 : ∀ s : St K, TotJoint (grow a sib 2 r y' [s] s.cl s.X : P (T K) _) 10 := fun _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  have w := simG_salted t1 t2
  have sf : (simG a r y y').Safe (fun (q : List (Msg K)) (c : Cell K) => (∀ i W, c = (6, [i, W], [], none) → brn a i W → i = 1) ∧
      ∀ x, c = (0, [0], [default], some x) → (stOf x).1.id = 1 → x ∈ q) [] := by
    simp [simG, SG.Safe, SG.lift, grow, prove, sib, mk0, Prog.bind, brn, dc_cd, hy', stOf]
  have H := (sound fun _ _ => fd).sound c
  have := sim_game' (light := False) (A := 1) (D0 := []) H rare False.elim keys trivial nofun (by positivity)
    (fun _ => by simp) w (SG.tagged _ _) (brn a)
  refine (avg_mono fun ω => pr_mono fun ρ E x n ⟨g, _⟩ => n ?_).trans (this.trans ((add_le_add le_rfl (avg_le fun ω =>
    (pr_zero ?_).le)).trans (by have := kap_le (K := K) 20; simp [kapL, size] at this ⊢; linarith)))
  · rintro ρ E x ⟨g, nb, F, i, j, u, z, W, s, p, n, tb, br⟩
    have sh := (shape (brn := brn a) w x (g.mono fun _ _ _ => .inl) nb i j).1
    have f := g.suffix j
    have s : (S a).Settled (((S a).marks ω (simG a r y y') [] (brn a)).pub F) z := by
      clear n tb br
      induction p with
      | refl => exact s
      | tail _ q ih =>
        obtain ⟨_, _, e, l⟩ := ih.stepSim H sh keys f q.1
        obtain ⟨_, q1, q2⟩ := q.2
        cases e.tab.symm.trans q1; exact (l _ q2).1
    obtain ⟨W', z', e, -⟩ := s.stepSim H sh keys f n
    cases e.tab.symm.trans tb
    obtain ⟨o, s1, s2⟩ := s
    obtain ⟨R, ⟨v, h1, -⟩, h2, -⟩ := seen_closed _ s2
    obtain ⟨_, -, -, h3⟩ := e.acc
    obtain ⟨_, h4, h5⟩ := ask_iff.1 h1
    cases h4; cases (h2.symm.trans h3 : R = W)
    have i1 := (safe_log sf x g (j.subset (List.mem_of_mem_filter (get_mem h5)))).1 _ _ rfl br
    obtain ⟨_, μ, -, -, a3, a4, -⟩ := ver_parts keys s1.1
    obtain ⟨v, h6⟩ := Option.isSome_iff_exists.1 e.one.2
    have h7 := e.one.1
    rw [one, a3] at h7; cases h7
    have h6 := List.mem_of_mem_filter (get_mem h6)
    have := (safe_log sf x g (j.subset h6)).2 _ rfl ((congrArg (·.1.id) a4).trans i1)
    rw [g.older_eq j h6] at this
    refine n ⟨μ, a3, now_rq w (f.suffix (List.tail_suffix F)) ((suffix_tail (older_suffix F _)).resolve_left fun e => ?_) this⟩
    have := (older_cons (f.get h6)).length_le
    rw [e] at this; simp at this
  · have e := x.ran.trans (play_end w nofun x).1
    have d := x.nodup trivial
    have hb := fun p i => (g.2 E List.nil_suffix List.suffix_rfl).1 _ _ (get_ofJoint (B := get E) (fun p i => d.get
      ((now_le w d List.nil_suffix List.suffix_rfl).1.sub i)) (p := p) i)
    rw [← now] at e
    generalize (S a).now ω (simG a r y y') [] E = s' at e hb
    simp only [simG, play, st0, Nat.lt_one_iff, dite_true, run_call, Option.bind_eq_some_iff] at e
    obtain ⟨sb, -, e⟩ := e
    obtain ⟨s, s1, e, -, r1⟩ := lift_run (t1 sb) e
    obtain ⟨u, s2, e, i, r2⟩ := lift_run (t2 s) e
    cases e
    obtain ⟨i0, e0, -⟩ := grow_ok (r1 _ fun p m => hb p (i m)) nofun (by simp) nofun nofun (.inl ⟨rfl, rfl⟩) (.inr hy)
    obtain ⟨i1, e1, -⟩ := grow_ok (r2 _ hb) i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr ⟨rfl, _, rfl⟩) (.inl (by simp [ap, e0.2]))
    exact ⟨nd u.k, (i1.settled c).1, e1.1, e1.2, (g.1 E List.nil_suffix List.suffix_rfl _ (i1.settled c).2).1⟩
end Joint
end LazyTwins
