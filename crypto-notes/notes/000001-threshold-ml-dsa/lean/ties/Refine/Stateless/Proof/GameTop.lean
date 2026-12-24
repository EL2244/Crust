import Refine.Stateless.Proof.GameMoves
import Refine.Stateless.Proof.Couple
/-! # The game on the code against the model's game

The run on the code and the run of the relay against the model's parties draw alike, and answer alike until a cookie or a
MAC is forged. -/
noncomputable section
namespace Refine.Stateless.Code
open Aeneas Aeneas.Std Result Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H Accepts)
open nunatak_stateless
open scoped ENNReal

/-! ## The code's host -/

theorem splay_bind {α β : Type} {x : SPlay α} {f : α → SPlay β} {c} (h : x >>= f = .ok c) : ∃ a, x = .ok a ∧ f a = .ok c := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
/-- No call has failed, and the sessions that passed are valid. -/
def Sane (st : State) : Prop := st.broke = false ∧ ∀ p ∈ st.passed, Named2 p
theorem spec_sane {O J D m st y} (h : specPlay O J D m st = .ok y) (k : Sane st) : Sane y.2 := by
  cases m with
  | nonces rq => obtain ⟨_, -, h⟩ := splay_bind h; obtain ⟨_, -, h⟩ := splay_bind h; cases h; exact k
  | attempts rq₁ rq₂ err =>
    obtain ⟨⟨x, l₁⟩, h₁, h⟩ := splay_bind h
    obtain ⟨⟨x', l₂⟩, h₂, h⟩ := splay_bind h
    dsimp only at h
    split at h
    · cases h
    rename_i e
    obtain rfl := not_not.1 e
    obtain ⟨_, v, h⟩ := splay_bind h
    obtain ⟨_, -, h⟩ := splay_bind h
    cases h
    refine ⟨k.1, fun p m => (List.mem_append.1 m).elim (k.2 p) fun m => ?_⟩
    obtain rfl := List.mem_singleton.1 m
    exact ⟨_, _, _, elim_ok h₁, elim_ok h₂, (honestS_ok v).1⟩
  | _ => obtain ⟨_, -, h⟩ := splay_bind h; obtain ⟨_, -, h⟩ := splay_bind h; cases h; exact k
theorem host_some [nunatak_stateless.Ext] {O J} {D : Live} (RD : Reads) (ST : ∀ e, Steps O D.K e (D.stored e))
    (WH : ∃ n, D.K.M = .full n) (m : Move) {st} (k : Sane st) : host J (some D) m st = pure (match specPlay O J D.toDealt m st with
      | .ok y => (by cases m <;> exact some (.ok y.1), y.2)
      | .error e => (by cases m <;> exact e.map .error, st)) := by
  have : Fact (∃ n, D.K.M = .full n) := ⟨WH⟩
  have e := play_eq (J := J) RD ST m st k.2
  have h : ∃ y, (play J D m st).run = ok y := ⟨_, e⟩
  have c : h.choose = specPlay O J D.toDealt m st := by simpa using h.choose_spec.symm.trans e
  unfold host
  dsimp only
  rw [dif_pos h, c]
  generalize specPlay O J D.toDealt m st = x
  cases x <;> cases m <;> rfl

/-! ## The two hosts -/

variable {a : Rho × Mat} {s : Pair} {J : Party} {n : Named} {M : Names} {Z : Seals} {key : Party → KeyPiece} {F : Pieces}
  {κ : Party → Party → TagKey}
variable (a s J n Z key F κ) in
/-- The relay served by the model's parties, on the notes and the book. -/
def joint (alive : Prop) (m : Move) (u : Notes × Book) : world.Prog (m.Reply × Notes × Book) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay a (image a.2 s) J n Z alive m u.1).serve (bookHost a s J key F κ) u.2
theorem joint_alive {alive : Prop} (h : alive) (m : Move) (u : Notes × Book) {r}
    (e : semB a s J key F κ (answer a (image a.2 s) J n Z m) u.1 u.2 = pure r) :
    joint a s J n Z key F κ alive m u = pure (by cases m <;> exact said r.1.1, r.1.2, r.2) := by
  unfold joint relay
  rw [if_pos h, serve_map]
  have e' : ((answer a (image a.2 s) J n Z m).run.run u.1).serve (bookHost a s J key F κ) u.2 = pure r := e
  rw [e']; cases m <;> rfl
theorem joint_dead {alive : Prop} (h : ¬ alive) (m : Move) (u : Notes × Book) :
    joint a s J n Z key F κ alive m u = pure (by cases m <;> exact none, u.1, u.2) := by
  unfold joint relay
  rw [if_neg h]; rfl
theorem joint_ret (alive : Prop) (m : Move) (u : Notes × Book) : ∃ r, joint a s J n Z key F κ alive m u = pure r ∧
    (u.1.forged = true → r.2.1.forged = true) := by
  by_cases h : alive
  · obtain ⟨r, e, k⟩ := (ret_answer a (image a.2 s) J n Z m).out u.1 u.2
    exact ⟨_, joint_alive h m u e, k⟩
  · exact ⟨_, joint_dead h m u, id⟩
section Live
variable [nunatak_stateless.Ext] (hM : M.Ok) (kd : Z.kd = M.kd) (T : Truth s J n key F κ) {live : Option Live} {alive : Prop}
  (RD : Reads) (hl : live = none ∧ ¬ alive ∨ alive ∧ ∃ stored, live = some ⟨dealtAt a s M Z key F κ, stored⟩ ∧
    ∀ e, Steps (oracles M F κ) (dealtAt a s M Z key F κ).K e (stored e))
include RD hl in
theorem host_sane (m : Move) {st} (k : Sane st) : ∃ r, host J live m st = pure r ∧ Sane r.2 := by
  rcases hl with ⟨rfl, -⟩ | ⟨-, stored, rfl, ST⟩
  · exact ⟨_, rfl, k⟩
  · refine ⟨_, host_some (D := ⟨_, stored⟩) RD ST ⟨_, rfl⟩ m k, ?_⟩
    split
    exacts [spec_sane ‹_› k, k]
include hM kd T RD hl in
theorem move_step (m : Move) {st N b} (k : Sane st) (I : Inv a s J M Z key F κ st N b) : ∃ r r',
    host J live m st = pure r ∧ joint a s J n Z key F κ alive m (N, b) = pure r' ∧
    (r'.2.1.forged = true ∨ r.1 = r'.1 ∧ Inv a s J M Z key F κ r.2 r'.2.1 r'.2.2) := by
  rcases hl with ⟨rfl, h⟩ | ⟨h, stored, rfl, ST⟩
  · exact ⟨_, _, rfl, joint_dead h m _, .inr ⟨rfl, I⟩⟩
  obtain ⟨r, e, g⟩ : ∃ r, semB a s J key F κ (answer a (image a.2 s) J n Z m) N b = pure r ∧ (r.1.2.forged = true ∨
      Agrees a s J M Z key F κ st (specPlay (oracles M F κ) J (Live.mk (dealtAt a s M Z key F κ) stored).toDealt m st) r) := by
    cases m with
    | nonces rq => exact (agrees_nonces I _ rq).imp fun _ => .imp_right .inr
    | attempts rq₁ rq₂ err => exact agrees_attempts I _ rq₁ rq₂ err
    | step6 j => exact (agrees_step6 hM kd T I j).imp fun _ => .imp_right .inr
    | step7 j m6 => exact (agrees_step7 hM kd T I j m6).imp fun _ => .imp_right .inr
    | step8 j m7 => exact (agrees_step8 hM kd T I j m7).imp fun _ => .imp_right .inr
    | step9 j m6 m8 => exact (agrees_step9 hM kd T I j m6 m8).imp fun _ => .imp_right .inr
  refine ⟨_, _, host_some (D := ⟨_, stored⟩) RD ST ⟨_, rfl⟩ m k, joint_alive h m _ e, g.imp_right ?_⟩
  clear g
  generalize specPlay _ _ _ m st = x
  cases x <;> cases m <;> exact fun g => ⟨(congrArg said g.1).symm, g.2⟩
theorem host_fn (live : Option Live) : ∃ f, host J live = fnHost f := ⟨_, rfl⟩
include RD hl in
/-- No call fails in the second stage. -/
theorem stage_sane {β : Type} (P : Prog Move Move.Reply β) (E : β × State → Prop) (imp : ∀ r, r.2.broke = false → ¬ E r) :
    world.env.law (E <$> P.serve (host J live) ⟨[], ∅, false⟩) True = 0 := by
  obtain ⟨f, hf⟩ := host_fn (J := J) live
  have := pr_couple (f₂ := f) (bad := fun _ => False) world.env f (fun x y => x = y ∧ Sane x) (fun _ _ => id)
    (fun m x y ⟨e, k⟩ _ _ => by
      subst e
      obtain ⟨r, e, k⟩ := host_sane (J := J) RD hl m k
      rw [hf] at e
      exact ⟨rfl, rfl, pure_inj.1 e ▸ k⟩) E (fun _ => False) (fun b x _ r _ e => imp _ r.2.1 e) P
    (s := ⟨[], ∅, false⟩) (.inl ⟨rfl, rfl, nofun⟩)
  rw [hf]
  simpa [Env.law_true, mean_lawWith_map, ind] using this
include hM kd T RD hl in
/-- The second stage on both sides. -/
theorem stage_le {β : Type} (P : Prog Move Move.Reply β) (E₁ : β × State → Prop) (E₂ : (β × Notes) × Book → Prop)
    (imp : ∀ o st N b, st.broke = false → Inv a s J M Z key F κ st N b → E₁ (o, st) → E₂ ((o, N), b)) :
    let R := (P.serve (relay a (image a.2 s) J n Z alive) ⟨[], 0, [], false⟩).serve (bookHost a s J key F κ) ⟨∅, ∅, ∅⟩
    world.env.law (E₁ <$> P.serve (host J live) ⟨[], ∅, false⟩) True ≤
      world.env.law (E₂ <$> R) True + world.env.law ((·.1.2.forged = true) <$> R) True := by
  obtain ⟨f, hf⟩ := host_fn (J := J) live
  choose g hg mono using joint_ret (a := a) (s := s) (J := J) (n := n) (Z := Z) (key := key) (F := F) (κ := κ) alive
  have eg : joint a s J n Z key F κ alive = fnHost g := funext₂ hg
  intro R
  have eR : R = (fun r => ((r.1, r.2.1), r.2.2)) <$> P.serve (fnHost g) (⟨[], 0, [], false⟩, ⟨∅, ∅, ∅⟩) := by
    rw [← eg]; exact serve_serve_pair ..
  rw [hf, eR, Functor.map_map, Functor.map_map]
  have I₀ : Inv a s J M Z key F κ ⟨[], ∅, false⟩ ⟨[], 0, [], false⟩ ⟨∅, ∅, ∅⟩ :=
    ⟨.nil, rfl, by simp, fun _ _ _ h => absurd h List.not_mem_nil⟩
  refine pr_couple (f₂ := g) (bad := fun u => u.1.forged = true) world.env f
    (fun x u => Sane x ∧ Inv a s J M Z key F κ x u.1 u.2) mono (fun m x u r _ nb => ?_) E₁
    (fun r => E₂ ((r.1, r.2.1), r.2.2)) (fun o x u r _ => imp o x u.1 u.2 r.1.1 r.2) P
    (.inl ⟨⟨rfl, fun _ h => absurd h List.not_mem_nil⟩, I₀⟩)
  obtain ⟨k, I⟩ := r
  obtain ⟨r, r', e, e', c⟩ := move_step hM kd T RD hl m k I
  obtain ⟨r₀, e₀, k'⟩ := host_sane (J := J) RD hl m k
  rw [hf] at e e₀
  rw [eg] at e'
  obtain rfl := pure_inj.1 e
  obtain rfl := pure_inj.1 e₀
  obtain rfl := pure_inj.1 e'
  exact (c.resolve_left nb).imp_right fun I => ⟨k', I⟩
end Live

/-! ## The runs -/

theorem law_seq {α : Type} (l : PMF α) (f : α → world.Prog Prop) :
    world.env.law (sample l >>= f) True = mean l fun x => world.env.law (f x) True := by
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]; simp only [mean_ind_true]
theorem matrix_eq : world.matrix = (fun rho => (rho, expand rho)) <$> sample (unif Rho) := rfl
set_option synthInstance.maxSize 2048 in
/-- The run against the model's parties, with what it fixes and the last book. -/
def fullRun {β : Type} (J : Party) (M : Names) (A : Adversary β) : world.Prog (Dealt × (β × Notes) × Book) := do
  let a ← world.matrix; let s ← sample Stock.key
  let (n, x) ← sample ((forger J M A fun _ => ([], ⟨[], 0, fun _ => false⟩)).first (a, image a.2 s))
  let key := update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j)
  let own ← sample (unif (Dig → Index → NoncePiece × (Index → AttemptPiece)))
  let F : Pieces := fun l ν =>
    (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i))
  let κ := update n.tagKey J (← sample (unif (Party → TagKey)))
  (dealtAt a s M x.2.2.2 key F κ, ·) <$>
    (through J A x fun W => keyTags (κ J W) (key W)).serve (bookHost a s J key F κ) ⟨∅, ∅, ∅⟩
theorem chance_eq {β : Type} (J M) (A : Adversary β) (E : β × Notes → Prop) :
    chance J M A E = world.Pr ((E ·.2.1) <$> fullRun J M A) := by
  simp only [chance, fullRun, _root_.map_bind, Functor.map_map]; rfl
theorem gameOn_eq (J M) (A : Adversary Output) (event) : gameOn event H expand J (toModel J M A) =
    (fun r => let m := r.2.1.1.message; let σ := r.2.1.1.signature; let pk := PK.of r.1.K.a r.1.K.t
      event (Accepts r.1.K.a r.1.K.t m σ) (m ∉ r.2.2.approved ∨ ¬ IsSignature H r.1.K.a.2 r.1.s J r.1.F (muOf H pk m) σ)
        (settledCount H r.1.K.a.2 pk r.1.s r.1.F r.2.2)) <$> fullRun J M A := by
  simp only [gameOn, toModel, forger, fullRun, _root_.map_bind, Functor.map_map, serve_map, bind_map_left, accepts_eq,
    pure_bind, bind_pure_comp]
  rfl
theorem truth_of (s : Pair) (J : Party) (n : Named) (own : Dig → Index → NoncePiece × (Index → AttemptPiece))
    (k : Party → TagKey) : Truth s J n (update n.key J ((modq s.1, modq s.2) - ∑ j ∈ univ.erase J, n.key j))
      (fun l ν => (update (n.pieces l ν).1 J (own l ν).1, fun i => update ((n.pieces l ν).2 i) J ((own l ν).2 i)))
      (update n.tagKey J k) := by
  refine ⟨fun j h => update_of_ne h .., ?_, fun l ν j h => ⟨update_of_ne h .., fun i => update_of_ne h ..⟩,
    fun P W h => by rw [update_of_ne h]⟩
  rw [sum_update_of_mem (mem_univ _), sdiff_singleton_eq_erase, sub_add_cancel]
/-- The parties exist exactly when ExpandA ends, and then their calls are the steps. -/
theorem live_cases (EV : Evaluates) (W : Words64) (C : Outside) (hM : M.Ok) (rho : Rho) (pair d) :
    let D := dealtAt (rho, expand rho) s M (seals M J pair d) key F κ
    let live : Option Live := if h : ∃ stored : Party → keys.Keys, ∀ e, HoldsKeys D.K e (stored e) then
      some ⟨D, h.choose⟩ else none
    decide (live.isSome ≠ decide (Expands rho)) = false ∧ (live = none ∧ ¬ Expands rho ∨ Expands rho ∧
      ∃ stored, live = some ⟨D, stored⟩ ∧ ∀ e, @Steps (oracles M F κ) D.K (C.X (oracles M F κ)) e (stored e)) := by
  intro D live
  have i := stored_iff (K := D.K) rfl hM.2.2 hM.2.1 (fun _ => List.length_ofFn) (fun _ _ => List.length_ofFn) M.rules rfl rfl
  by_cases h : Expands rho
  · have e : live = some ⟨D, (i.2 h).choose⟩ := dif_pos (i.2 h)
    exact ⟨by simp [e, h], .inr ⟨h, _, e, fun e => (@(EV W).2 (C.X _) _ _ e _ (C.runs _) rfl ((i.2 h).choose_spec e)).1⟩⟩
  · have e : live = none := dif_neg (mt i.1 h)
    exact ⟨by simp [e, h], .inl ⟨e, h⟩⟩
theorem run_le (EV : Evaluates) (W : Words64) (C : Outside) (hM : M.Ok) {β : Type} (A : Adversary β)
    (P₁ : Dealt × β × State → Prop) (P₂ : Dealt × (β × Notes) × Book → Prop)
    (imp : ∀ D o st N b, D.K.a.2 = expand D.K.a.1 → st.broke = false → st.approved = b.approved →
      b.passed = {S | ∃ p ∈ st.passed, ∃ x ∈ started true p.1, S = x.1.model} → P₁ (D, o, st) → P₂ (D, (o, N), b)) :
    world.Pr (P₁ <$> run J C M A) ≤ world.Pr (P₂ <$> fullRun J M A) + forgery J M A := by
  rw [forgery, chance_eq]
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  simp only [run, fullRun, forger, matrix_eq, _root_.map_bind, bind_map_left, Functor.map_map, bind_pure_comp, law_seq,
    mean_bind, mean_map, ← mean_add]
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => mean_mono _ fun ⟨n, pair, x⟩ _ => mean_mono _ fun d _ =>
    mean_mono _ fun own _ => mean_mono _ fun k _ => ?_
  obtain ⟨e, hl⟩ := live_cases (s := s) (J := J) EV W C hM rho pair d
  erw [e]
  exact @stage_le _ _ _ _ _ _ _ _ _ (C.X _) hM rfl (truth_of s J n own k) _ _ (EV W).1 hl _ _ _ _
    fun o st N b h I => imp _ o st N b rfl h I.approved I.book

/-- **No call fails to return, and the adversary sees what the model's run shows.** -/
theorem simulates (EV : Evaluates) : Simulates := by
  intro W C M J β A hM
  refine ⟨?_, fun E => ?_⟩
  · refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ?_)
    simp only [run, matrix_eq, _root_.map_bind, bind_map_left, Functor.map_map, bind_pure_comp, law_seq]
    refine le_antisymm (mean_le _ fun rho _ => mean_le _ fun s _ => mean_le _ fun ⟨n, pair, x⟩ _ => mean_le _ fun d _ =>
      mean_le _ fun own _ => mean_le _ fun k _ => ?_) zero_le
    obtain ⟨e, hl⟩ := live_cases (s := s) (J := J) EV W C hM rho pair d
    erw [e]
    exact (@stage_sane _ _ _ _ _ _ _ _ (C.X _) _ _ (EV W).1 hl _ _ _ fun r h => by simp [h]).le
  · rw [chance_eq]
    exact run_le EV W C hM A _ _ fun _ _ _ _ _ _ _ _ _ => id
/-- **A win on the code is a win in the model.** -/
theorem carried (EV : Evaluates) : Carried := by
  intro W C M J A cap hM
  rw [gameOn_eq]
  refine run_le EV W C hM A _ _ fun D o st N b hA hb ha hp w => ?_
  obtain ⟨v, nw, c⟩ := w.resolve_left (by simp [hb])
  refine ⟨accepted hA o v, ha ▸ nw, ?_⟩
  unfold settledCount at c ⊢
  exact hp ▸ c

end Refine.Stateless.Code
