import Gyre.Records.Proof.FollowPut
import Gyre.Records.Proof.FollowStill
import Gyre.Records.Proof.FollowGiftless
/-! # In game 4 the parcel of an honest giver for an honest newcomer is the private stream, and its share is noted -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice pick node pointsOf tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
variable {p : Setup} {π : Primitives} {g : Whole p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p} {gf : ℕ → Party p → Vec 5 Fq}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {s s' u : Shadow p π} {t t₁ : Reshare.State p} {α : Type}
/-- Each signed parcel on a link is the private stream alone. -/
def Sealed (g : Whole p π) (z : Seeds p.N π) (enc : Text p π → Bytes) (b : Book p.N π) : Prop :=
  ∀ i sid V a, (i, enc (.gift sid V a)) ∈ b.signed → ∀ j ∉ p.C, ∀ w ∈ a j, ∀ K ∈ secret z (sid.1.taker j) w.1,
    w.2 = fun k : Fin (5 * 256) => nth (gPriv g (.give K w.1 sid V i j) : Long) k
structure Gifted (g : Whole p π) (z : Seeds p.N π) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
    (s : Shadow p π) (gf : ℕ → Party p → Vec 5 Fq) : Prop where
  sealed : Sealed g z enc s.book
  noted : Noted Γ H E s.state gf
theorem Gifted.start : Gifted g z enc Γ H E Full.start.shadow 0 :=
  ⟨fun _ _ _ _ h => by simp [Full.start, Book.empty] at h, fun _ _ h => by simp [Full.start] at h⟩
theorem Gifted.note (G : Gifted g z enc Γ H E s gf) (x) : Gifted g z enc Γ H E s (noteAt Γ H E x s.state gf) :=
  ⟨G.sealed, by cases x; exacts [G.noted, G.noted.note _]⟩
theorem noteAt_noted (mv : Move p π) (a : State p π) : noted Γ H E a (noteAt Γ H E (.inr mv) a gf) mv = noteAt Γ H E (.inr mv) a gf :=
  noted_noted ..
/-- The code leaves the state alone and signs no parcels. -/
def Spares (g : Whole p π) (enc : Text p π → Bytes) (c : Sim p π α) (P : α → Prop) : Prop := ∀ s, ∀ r ∈ (lft g c s).support,
  P r.1 ∧ r.2.state = s.state ∧ ∀ i sid V a, (i, enc (.gift sid V a)) ∈ r.2.book.signed → (i, enc (.gift sid V a)) ∈ s.book.signed
theorem Blind.spares {c : Sim p π α} (b : Blind c) : Spares g enc c fun _ => True := fun s r hr =>
  let h := leaves_fixed (b s _ (same_refl _)).2 r hr; ⟨trivial, h.1, fun _ _ _ _ e => h.2 ▸ e⟩
theorem runs_state {wd} {c : Code p π α} {a} (run : (reader g z wd ω gf).Runs c s a u) : u.state = s.state :=
  lawWith_inv (Inv := fun v : Shadow p π => v.state = s.state) (fun c v hv r hr => hv ▸ by
    cases c with
    | inl c => simp only [reader, lft, codeHost, fixed_map] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    | inr c => exact (leaves_fixed (blind_trueRead z wd ω gf c v _ (same_refl _)).2 r hr).1) c rfl _ run
theorem spares_run {wd} (ω : Coins p) {c : Code p π α} {P} (k : Calm c) (h : Giftless enc c) (l : Leaves P c) : Spares g enc (run z wd c) P := fun s r hr => by
  rw [← k.run (ω := ω) (gf := 0), lft_trueRun] at hr
  have run : (reader g z wd ω 0).Runs c s r.1 r.2 := hr
  exact ⟨run.leaves l, runs_state run, fun _ _ _ _ e => h.old run e⟩
/-- A step that spares the state, and then the rest. -/
theorem Spares.seq {β : Type} {c : Sim p π α} {f : α → Sim p π β} {P} (h : Spares g enc c P) {st : State p π} {Q : β × Shadow p π → Prop}
    (e : s.state = st) (S : Sealed g z enc s.book)
    (k : ∀ a u, P a → u.state = st → Sealed g z enc u.book → ∀ r ∈ (lft g (f a) u).support, Q r) : ∀ r ∈ (lft g (c >>= f) s).support, Q r := by
  intro r hr
  rw [lft_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨a, b, d⟩ := h s y hy
  exact k y.1 y.2 a (b.trans e) (fun i sid V a m => S i sid V a (d i sid V a m)) r hr
theorem tri_ahead {D} (L : Listed g s) (mv : Move p π) : Tri g D (ahead mv) s fun _ u => Grown g s u := by
  cases mv <;> try exact .pure (.refl L)
  · exact .map ((Tri.task L _).imp fun _ _ m => m.1)
  · exact .map ((Tri.pair L _ _).imp fun _ _ m => m.1)
  · refine .get ?_
    split
    · split
      · exact .map ((Tri.view L _ _).imp fun _ _ m => m.1)
      · exact .pure (.refl L)
    · exact .pure (.refl L)
theorem not_deal {mv : Move p π} : ¬ (mv matches .deal ..) ∨ mv.kind = 3 := by cases mv <;> simp [Move.kind]
theorem calm_list (σ n) (x : Proc p π) (M e a b c) : Calm (checkList enc σ n x M e a b c) :=
  .bind (Path.each' fun i => by cases M i; exacts [Calm.pure _, Calm.signedBy ..]) fun _ => .bind (Path.each' fun _ => Calm.signedBy ..) fun _ =>
    .bind (Path.each' fun _ => by split; exact Calm.pure _; split; exacts [Calm.linkTo .., Calm.pure _]) fun _ => .pure _
theorem calm_header (x : Proc p π) (M e links k coins mine κ item γ sigma) :
    Calm (publish enc x M e links k coins mine κ item (fun _ => pure γ) sigma) :=
  .bind (Path.each' fun l => by cases links l; exacts [Calm.pure _, Calm.map _ (.map _ (.ask _ trivial))]) fun _ => .bind (.pure _) fun _ =>
    .bind (.use _) fun _ => .pure _
variable (inj : Injective enc) (T : TiedAt g z (widthOf Γ H E) ω gf enc s s' t) (G : Gifted g z enc Γ H E s gf)
include inj T G
theorem gifted_deal {n x} (hx : s.state.procs[n]? = some x) (M e a b) :
    ∀ r ∈ (lft g (dealSim z keys ω enc Γ H E s.state.seeds n x M e a b) s).support, Gifted g z enc Γ H E r.2 gf := by
  have stay {u : Shadow p π} (e : u.state = s.state) (S : Sealed g z enc u.book) :
      ∀ r ∈ (lft g (pure {} : Sim p π (Sent p π)) u).support, Gifted g z enc Γ H E r.2 gf := fun r hr => by
    cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨S, e ▸ G.noted⟩
  unfold dealSim
  refine (Blind.lift _).spares.seq rfl G.sealed fun coins _ _ e S => ?_
  refine (spares_run ω (P := fun o => o.isSome → x.members = none) (calm_list ..) (Quiet.checkList ..).giftless
    (lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => lv_pure fun c => ?_)).seq e S fun o _ hm e S => ?_
  · split at c; exacts [‹_ ∧ _›.1, by cases c]
  rcases o with _ | links; · exact stay e S
  refine (Blind.batch _).spares.seq e S fun o _ _ e S => ?_
  rcases o with _ | sid; · exact stay e S
  refine (Blind.idealG _).spares.seq e S fun γ _ _ e S => (Blind.lift _).spares.seq e S fun _ _ _ e S =>
    Spares.seq (Blind.spares (.each fun _ => by exact .hidden _)) e S fun κ _ _ e S => ?_
  refine (spares_run ω (P := fun y : Sent p π × Proc p π => y.2.said = x.said) (calm_header ..) (.publish inj ..)
    (lv_seq _ fun _ => lv_seq _ fun _ => lv_seq _ fun _ => rfl)).seq e S fun y u hy e S r hr => ?_
  cases (PMF.mem_support_pure_iff ..).1 hr
  refine ⟨S, G.noted.same (e ▸ List.prefix_rfl) (fun n x h => (T.good.procs n x h).holds) fun m w hw => ?_⟩
  dsimp only at hw; rw [e] at hw
  by_cases c : n = m
  · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1] at hw; cases hw
    exact .inr (hy.trans ((T.good.procs n x hx).idle (hm rfl)).2.2.1)
  · rw [List.getElem?_set_ne c] at hw; exact .inl hw
theorem gifted_runs {mv : Move p π} (hk : mv.kind ≠ 3) (hg : noted Γ H E s.state gf mv = gf) {o}
    (run : (reader g z (widthOf Γ H E) ω gf).Runs (drive enc Γ H E mv s.state) s o u) : Sealed g z enc u.book ∧ Noted Γ H E o.2 gf := by
  have hd := not_deal.resolve_right hk
  refine ⟨?_, run.leaves (drive_noted G.noted hd hg fun n x h => (T.good.procs n x h).holds) (run.leaves (drive_grows ..)).2⟩
  rcases drive_giftless (Γ := Γ) (H := H) (E := E) inj mv hd s.state with h | ⟨n, x, M, V, w, k, old, R, r, rfl, hx, hM, hV, hh, hp, hj⟩
  · exact fun i sid V a m => G.sealed i sid V a (h.old run m)
  rw [drive_steps (mv := .release n) enc Γ H E trivial, show s.state.procs[(Move.release n).proc]? = some x from hx, Option.elim_some, hM, Option.elim_some,
    step_hand hV hh hp hj] at run
  obtain ⟨l, v, r1, run⟩ := run.bind
  have S : Sealed g z enc v.book := fun i sid V a m => G.sealed i sid V a ((Quiet.reach ..).old r1 m)
  rcases l with _ | links
  · exact run.pure.2 ▸ S
  obtain ⟨o, r0, -⟩ := run.map
  rw [hand_eq] at r0
  obtain ⟨a, _, r2, r3⟩ := r0.bind
  obtain ⟨rfl, rfl⟩ := still_wrapUp _ _ _ _ _ _ _ r2
  obtain ⟨σ, r4, -⟩ := r3.map
  refine fun i sid U a m => (r4.sign i _ m).elim (S i sid U a) fun ⟨e1, e2⟩ j hj' y hy K hK => ?_
  cases inj e2; subst e1
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hy
  have f := T.good.procs n x hx
  have lk : secret z (Job.taker x.job j) c.1 = some c.2 := by rw [hj]; exact (reach_runs T.good hx hj r1 j).2 c hc hj'
  obtain rfl : c.2 = K := Option.some.inj (lk.symm.trans hK)
  funext k
  have gn : gf n j = fun k : Fin (5 * 256) => (slice w j).getD k 0 := by rw [← hg, noted_tell hx hp hj, update_self]; simp only [if_neg hj']
  simp only [giftRead_link (sid := (x.job, M.1)) f.honest lk, (f.dealt M hM).1, Option.getD_some, gn, add_sub_cancel]
theorem gifted_drive {mv : Move p π} (hk : mv.kind ≠ 3) (hg : noted Γ H E s.state gf mv = gf) :
    ∀ r ∈ (lft g (driveSim z ω gf enc Γ H E mv) s).support, Gifted g z enc Γ H E r.2 gf := by
  intro r hr
  unfold driveSim at hr
  rw [lft_get, lft_bind] at hr
  obtain ⟨⟨_, u⟩, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have m : Grown g s u := fixed_support (tri_ahead (D := fun _ => True) T.listed mv) _ hu
  rw [lft_bind, lft_trueRun, ← m.state] at hr
  obtain ⟨⟨o, v⟩, run, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  have nt : noted Γ H E u.state gf (sieved s mv) = gf := by
    rw [m.state, ← hg]
    unfold sieved sieve; split; · rw [hg]; exact hg
    split
    · split <;> first | rfl | (rw [hg]; exact hg)
    · rw [hg]; exact hg
  obtain ⟨S, N⟩ := gifted_runs inj (T.grown m) ⟨by rw [m.eq]; exact G.sealed, m.state ▸ G.noted⟩ (sieved_kind mv ▸ hk) nt run
  dsimp only at hr; rw [lft_modify] at hr
  split_ifs at hr <;> cases (PMF.mem_support_pure_iff ..).1 hr <;> exact ⟨S, N⟩
omit T G in
/-- Every call keeps the invariant of gifts. -/
theorem Gifted.step {gf₀} (T : TiedAt g z (widthOf Γ H E) ω gf₀ enc s s' t) (G : Gifted g z enc Γ H E s gf₀) (x) :
    ∀ r ∈ (lft g (hostSim z keys ω (noteAt Γ H E x s.state gf₀) enc Γ H E x) s).support,
      Gifted g z enc Γ H E r.2 (noteAt Γ H E x s.state gf₀) := by
  have G' := G.note x
  rcases x with x | mv
  · intro r hr
    obtain ⟨-, a, b⟩ := (Blind.read z _ False x).spares (enc := enc) s r hr
    exact ⟨fun i sid V c m => G.sealed i sid V c (b i sid V c m), a ▸ G.noted⟩
  by_cases hk : mv.kind = 3
  swap; · rw [host_other hk]; exact gifted_drive inj T.regift G' hk (noted_noted ..)
  obtain ⟨n, M, e, a, b, rfl⟩ : ∃ n M e a b, mv = .deal n M e a b := by cases mv <;> simp_all [Move.kind]
  cases hx : s.state.procs[n]? with
  | some x =>
    have := gifted_deal (keys := keys) inj T G hx M e a b
    simpa only [lft, hostSim, Move.proc, hx, noteAt, Records.noted] using this
  | none =>
    intro r hr
    simp only [lft, hostSim, Move.proc, hx] at hr
    change r ∈ (lft g (driveSim z ω gf₀ enc Γ H E (.deal n M e a b)) s).support at hr
    unfold driveSim at hr
    rw [lft_get, show sieved s (.deal n M e a b) = .deal n M e a b by unfold sieved sieve; simp only [Move.proc, hx, ite_self], drive_deal, hx] at hr
    cases (PMF.mem_support_pure_iff ..).1 hr; exact G
end Gyre.Records
