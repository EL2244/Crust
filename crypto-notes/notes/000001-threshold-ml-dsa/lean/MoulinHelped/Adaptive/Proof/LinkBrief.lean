import MoulinHelped.Adaptive.Proof.LinkBriefCalls
import MoulinHelped.Adaptive.Proof.LinkBriefNear
import MoulinHelped.Adaptive.Proof.LinkStrip
/-! # A round of four, in the game and at the simulator with notes -/
noncomputable section
variable [MoulinHelped.Adaptive.Bad] [MoulinHelped.Adaptive.Link.Side]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.UpBrief
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Brief (Flat)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s s' s₂ : State G} {ds : List (Due G)} {γ γ' : Gap G} {l l' : List Box.KeyState} {C : Crowd G}
  {key : KeyInfo} {a : OnlineRun G} {S : Finset (Party G)} {K : Size} {p q : Passed' G} {c : ℕ} {n n' : Notes G} {y : Moved G} {β : Type}

/-- The notes with the value u for the mask of d. -/
def masked (n : Notes G) (d : Transcript G) (u : Vals) : Notes G := { n with masks := update n.masks d u }
/-- The notes with the message v of run a. -/
def said (n : Notes G) (a : OnlineRun G) (v : Vals) : Notes G := { n with sent := update n.sent a.transcript (update (n.sent a.transcript) a.party v) }
omit [Side] in
theorem pad_eq (f : Outgoing G OutputShares) (x : Vals) (s : State G) : onBox G g (Sim.freeHooks.pad a f x s n) l =
    if f.holds (s.last a) then (unif (Flat × Flat)).bind fun u => let m := masked n a.transcript (nth u.2)
      if s.Last a then (onBox G g (Sim.close a f s m) l).map fun r =>
        let v := r.1.1 - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, r.1.2.sent a.transcript i
        ((s.formed a f (v + x), said r.1.2 a v), r.2)
      else PMF.pure ((s.formed a f (nth u.1 + x), said m a (nth u.1)), l)
    else PMF.pure (((0, s), n), l) := by
  show onBox G g ((if f.holds (s.last a) then _ else _ : Sims G _) n) l = _
  by_cases hf : f.holds (s.last a)
  swap
  · rw [if_neg hf, if_neg hf]; rfl
  rw [if_pos hf, if_pos hf, sims_bind, Sim.drawLate, onBox_map, onBox_sample, PMF.map_comp, PMF.bind_map]
  refine congrArg _ (funext fun u => ?_)
  show onBox G g (Sim.say (nth u.1) a f x s (masked n a.transcript (nth u.2))) l = _
  unfold Sim.say
  dsimp only
  split_ifs
  · simp only [sims_bind, PMF.bind_bind]
    exact congrArg _ (funext fun r => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (PMF.pure_bind ..)))
  · rfl
omit [Side] in
theorem sims_brief (x : Vals) (P : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    onBox G g (State.fastSettle Sim.freeHooks c x P s n) l = match P.head g with
      | .send f k => (onBox G g (Sim.freeHooks.pad a f x (s.called g a P) n) l).map fun r => ((r.1.1.2.flew c a f k r.1.1.1, r.1.2), r.2)
      | _ => PMF.pure (((.quiet, s.called g a P), n), l) := by
  induction P with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ => intro s h; simp only [State.fastSettle, h, Option.elim, sims_map]; rfl
  | ask z k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    rw [sims_bind]
    erw [sims_lift]
    rw [fixed_serve, PMF.pure_map, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem lows_pure {r : β} (J : Joined g w s ds p γ l) (N : Noted g w s ds p q γ n l) :
    Lows g w ds p q (PMF.pure (r, s)) (PMF.pure (((r, strip (s.down γ l)), n), l)) :=
  fun F F' h => by rw [Up.mean_pure, Up.mean_pure]; exact h _ _ _ _ _ ((PMF.mem_support_pure_iff ..).2 rfl) J N
omit [Side] in
/-- The records stay when the points stay. -/
theorem Noted.tables (N : Noted g w s ds p q γ n l) (m : s.Later s') (e : γ'.pts = γ.pts) (e' : n'.coins = n.coins ∧ n'.moved = n.moved)
    (Y : Sided g s' (w.crowds ds) γ' l') (sent : ∀ d, n'.sent d = (s'.fast.pads.lookup d).getD 0)
    (sums : ∀ d, n'.sums d = (γ'.notes.lookup d).getD 0) (extra : n'.extra = γ'.extra) : Noted g w s' ds p q γ' n' l' where
  rids := N.rids
  len := e'.2 ▸ N.len
  recs C hC := let ⟨y, hy, ω, hω, x, hx, x', hx', R⟩ := N.recs C hC
    ⟨y, e'.2 ▸ hy, ω, e'.1 ▸ hω, x, hx, x', hx', fun j hj h => R.due j hj fun b hb e =>
      let ⟨b', hb', e1, e2, _⟩ := m.runs b hb; e2 ▸ h b' hb' (e1.trans e), e ▸ R.secret⟩
  sided := Y
  sent := sent
  sums := sums
  extra := extra
omit [Side] in
theorem Noted.waits (N : Noted g w s ds p q γ n l) (m : s.Later s') (e : s'.fast = { s.fast with waits := s'.fast.waits }) :
    Noted g w s' ds p q γ n l := N.tables m rfl ⟨rfl, rfl⟩ (sided_waits N.sided e) (by rw [e]; exact N.sent) N.sums N.extra
omit [Bad] [Side] in
theorem lookup_update {T : Transcript G → β} {L : List (Transcript G × β)} {z : β} (h : ∀ d, T d = (L.lookup d).getD z) (d : Transcript G) (v : β) (d') :
    update T d v d' = (((d, v) :: L).lookup d').getD z := by
  by_cases e : d' = d
  · subst e; simp
  · rw [update_of_ne e, h, List.lookup_cons, beq_false_of_ne e]

theorem pad_link (hG : G.Ok) (J : Joined g w s₂ ds p γ l) (N : Noted g w s₂ ds p q γ n l) (hC : (w.crowds ds)[C.no]? = some C)
    (ht : C.t = .batch S key K) (ha : s₂.runs[c]? = some a) (na : a.own.1 = C.no) (sh : C.Short a.transcript)
    (h6 : C.at a.transcript ≤ 6) (x : Vals) (k) : let f := C.briefSent g a.party a.transcript key
    (∀ r ∈ (fixed g (State.ideal a f x s₂)).support, Well w g (r.2.flew c a f k r.1).2 ds) →
    Lows g w ds p q ((fixed g (State.ideal a f x s₂)).map fun r => r.2.flew c a f k r.1)
      ((onBox G g (Sim.freeHooks.pad (a.less γ) f x (strip (s₂.down γ l)) n) l).map fun r => ((r.1.1.2.flew c (a.less γ) f k r.1.1.1, r.1.2), r.2)) := by
  intro f W
  have Y := N.sided
  have low (s₃ : State G) (γ' : Gap G) (l') (v) (e : γ'.pts = γ.pts) : (strip (s₃.down γ' l')).flew c (a.less γ) f k v =
      ((s₃.flew c a f k v).1, strip ((s₃.flew c a f k v).2.down γ' l')) :=
    congrArg (fun r : Response G × State G => (r.1, strip r.2)) (flew_less (s := s₃) (l := l') (c := c) (a := a) (f := f) (k := k) (v := v) e)
  have out (v N₀) (γ' : Gap G) (l') (e : γ'.pts = γ.pts) (r : Rises (G := G) l l') :
      let z := (strip (s₂.down γ l)).formed (a.less γ) f (v + x); let z' := told s₂ a f x v N₀
      z.2.flew c (a.less γ) f k z.1 = ((z'.2.flew c a f k z'.1).1, strip ((z'.2.flew c a f k z'.1).2.down γ' l')) := by
    rw [less_rise r]
    refine Eq.trans ?_ (low (told s₂ a f x v N₀).2 γ' l' _ e)
    obtain ⟨_, _, _, _⟩ := γ'
    obtain rfl : _ = γ.pts := e
    rfl
  rw [pad_eq, fixed_ideal]
  rw [fixed_ideal] at W
  by_cases hf : f.holds (s₂.last a)
  swap
  · have later := flew_later ha (s' := s₂) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ => id) f k 0
    rw [if_neg hf, if_neg (by exact hf), PMF.pure_map, PMF.pure_map]
    dsimp only
    rw [low _ _ _ _ rfl]
    exact lows_pure (joined_same J later rfl) (N.waits later rfl)
  rw [if_pos hf] at W ⊢
  rw [if_pos (by exact hf)]
  let post (u : Flat) := told s₂ a f x (message s₂ a f (nth u)) (noted s₂ a f (nth u))
  let fin (u : Flat) := ((post u).2.flew c a f k (post u).1).2
  have well (u) : Well w g (fin u) ds := W _ ((PMF.mem_support_map_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩)
  have mk (u) : (fin u).fast.marks.map (·.1) = (a.party, a.transcript) :: s₂.fast.marks.map (·.1) := rfl
  have later (u) : s₂.Later (fin u) := flew_later ha (s' := (post u).2) ⟨rfl, rfl, rfl, rfl⟩ (fun _ _ m => List.mem_cons_of_mem _ m) ..
  have A (u) : At g w (fin u) s₂ ds C key a { a with log := (f, { sum := (post u).1 }) :: a.log } S K :=
    ⟨well u, hC, ht, ⟨List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1), na, sh⟩, ⟨rfl, rfl, rfl⟩,
      (map_set_same (a' := { a with log := (f, { sum := (post u).1 }) :: a.log }) _ ha rfl).symm, Y.extra.1⟩
  have mem (u) : ((post u).2.flew c a f k (post u).1) ∈ (((unif Flat).map post).map fun r => r.2.flew c a f k r.1).support :=
    (PMF.mem_support_map_iff ..).2 ⟨post u, (PMF.mem_support_map_iff ..).2 ⟨u, PMF.mem_support_uniformOfFintype u, rfl⟩, rfl⟩
  have sent (u) (m : Notes G) (e : m.sent = n.sent) (d) : (said m (a.less γ) (message s₂ a f (nth u))).sent d = ((fin u).fast.pads.lookup d).getD 0 := by
    show update m.sent a.transcript (update (m.sent a.transcript) a.party _) d = _
    rw [e, N.sent a.transcript]; exact lookup_update N.sent ..
  intro F F' h
  rw [Up.mean_map, Up.mean_map, Up.mean_map, Up.mean_bind, Up.mean_unif_prod]
  by_cases last : s₂.Last a
  swap
  · refine Up.mean_mono _ fun u _ => (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun u' _ => ?_)
    have e : message s₂ a f (nth u) = nth u := if_neg last
    dsimp only
    rw [if_neg (by exact last), Up.mean_pure]
    refine (h _ _ γ (said (masked n a.transcript (nth u')) (a.less γ) (message s₂ a f (nth u))) l (mem u) (joined_same J (later u) rfl)
      (N.tables (later u) rfl ⟨rfl, rfl⟩ (sided_step (v := plainNote s₂ a f + s₂.macMask a (nth u) f.step) (v' := 0) (X := γ.extra C.no) Y (well u).tidy hC ht (A 0).under .refl rfl (mk u) rfl
        (by rw [if_neg last]; rfl) (update_eq_self ..).symm (absurd · last)) (sent u _ rfl) N.sums N.extra)).trans_eq
      ((congrArg (fun z => F' ((z, _), l)) (out _ (noted s₂ a f (nth u)) γ l rfl .refl)).symm.trans ?_)
    rw [e]; rfl
  obtain ⟨σ, π, eγ, H⟩ := (joined_same J (later 0) rfl).batch hC ht
  obtain ⟨y, hy, ω, -, x₁, -, x₂, -, R⟩ := N.recs C (List.mem_of_getElem? hC)
  have near : Near (y.secret + σ) C.tot := by
    have ok := (well 0).tidy.ok hC
    have hh : key.committee = C.t.committee := by rw [ht]; rfl
    have z := total_Z hG ok.1 (honest_count hG ok.1 (f_bounds hG ok (by rw [ht]; rfl)).2) σ
    have e (x : Output) (hx : x ≠ .pad) : secretOf C.t.parties C.t.f (γ C.no) x = σ x := by
      refine Eq.trans (total_congr fun j _ => ?_) (congrFun z x)
      rw [eγ, hh]
      dsimp only
      rw [Pi.add_apply, Pi.single_eq_of_ne hx, add_zero]
    have := R.secret (by rw [ht])
    refine ⟨fun x hx => ?_, fun i hi => ?_⟩
    · rw [← this.1 x hx, Pi.add_apply, Pi.add_apply, e x (by rcases hx with ⟨τ, rfl | rfl | rfl⟩ | rfl <;> nofun)]
    · rw [← this.2 i hi, Pi.add_apply, Pi.add_apply y.secret, e .key nofun]
  obtain ⟨V, l', e, M, m⟩ := calls hG (A 0) J Y (mk 0) (later 0) rfl eγ H sh.1.2 last (tot := y.secret + n.extra a.own.1) (fun τ => by
    rw [← near.nonce, N.extra, na]; simp only [Pi.add_apply, Pi.sub_apply]; abel) (if f.step matches .accept _ then g (.a key.rho) else 0)
  set γ₁ := more γ C.no V
  have ex : γ₁.extra C.no = n.extra a.own.1 + V := by rw [N.extra, na]; exact update_self ..
  have nr := near_secrets (l := l') (γ := γ₁) hG (A 0) eγ ex near
  obtain ⟨δ, hδ⟩ := (A 0).agree hG Y (mk 0) eγ sh.1.2 h6 last M m
  rw [Up.mean_comm]
  refine mean_shift δ fun u => (Up.mean_const _ _).symm.trans_le (Up.mean_mono _ fun u' _ => ?_)
  set m₁ := masked n a.transcript (nth (u + δ))
  have mask : m₁.mask a.transcript (y.secret + (n.extra a.own.1 + V)) f.step = (s₂.down γ₁ l').macMask (a.less γ₁) (nth (u + δ)) f.step :=
    (mask_eq (n := m₁) (s := s₂.down γ₁ l') (a := a.less γ₁) N.sums nr.noise f.step).trans (congrArg (State.macMask _ _ · _)
      (show update n.masks a.transcript (nth (u + δ)) a.transcript = _ from update_self ..))
  have sum : closing (strip (s₂.down γ l)) (a.less γ) f m₁ y V - ∑ i ∈ (a.transcript.task.signers \ G.corrupt).erase a.party, n.sent a.transcript i =
      message s₂ a f (nth u) := by
    have hs : (s₂.down γ₁ l').sharesOf (a.less γ₁).own.1 = (strip (s₂.down γ l)).sharesOf (a.less γ).own.1 := held_congr rfl
    rw [message, if_pos last, ← (hδ u).1, ← mask, N.sent, UpBrief.all, show (s₂.down γ₁ l').fast.extra (a.less γ₁).own.1 = _ from (congrArg γ₁.extra na).trans ex,
      hs, closing]
    rfl
  let v' := (f.body (update (y.secret + (n.extra a.own.1 + V)) .part 0)).sum + m₁.mask a.transcript (y.secret + (n.extra a.own.1 + V)) f.step
  let γ₂ : Gap G := { γ₁ with notes := (a.transcript, v') :: γ.notes }
  have J₂ : Joined g w (fin u) ds p γ₂ l' :=
    let J := joined_same M.1 (s' := fin u) ⟨fun b hb => by
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hb
      exact keeps_set (s := fin 0) (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (a' := { a with log := (f, { sum := (post u).1 }) :: a.log })
        rfl rfl id b hb |>.imp fun b' h => ⟨by have := h.1; rwa [show (fin 0).runs = s₂.runs.set c _ from rfl, List.set_set] at this, h.2⟩,
      fun _ => id, fun _ => id, fun _ _ => id, rfl⟩ rfl
    ⟨J.rids, J.due, J.hides, J.keys, J.counted⟩
  have Y₂ : Sided g (fin u) (w.crowds ds) γ₂ l' := sided_step (v' := v') Y (well u).tidy hC ht (A 0).under M.2.2 rfl (mk u) rfl
    (by rw [if_pos last]; rfl) rfl fun _ => by
    obtain ⟨-, h1, h2, h3⟩ := hδ u
    have lv {τ n} (hτ : τ ∈ C.ts a.transcript) (h : ∀ y, After g C a.transcript key τ y → y = n) : AtLevel C key τ l' n := by
      obtain ⟨hτ, k, T, hk, -, -, hT, -⟩ := M.try hG (well 0) hC ht (A 0).run.1 na sh hτ
      exact ⟨k, hk, T, hT, (h _ (m τ (told_lt (well 0).tidy hC hτ) k hk T hT)).ge⟩
    exact ⟨fun h5 => (congrArg₂ (· + ·) (nr.note a.party _ sh.1.2 h5) mask).trans (h1 h5), h2, h3, fun e τ hτ => lv hτ fun _ y => y.1 e hτ,
      fun e τ hτ => lv (live'_ts hτ).1 fun _ y => y.2.1 e hτ, fun e τ hτ t => lv (live'_ts hτ).1 fun _ y => y.2.2 e hτ t⟩
  dsimp only
  rw [if_pos (by exact last), close_eq (a := a.less γ) (n := masked n (a.less γ).transcript (nth (u + δ))) ((A 0).t.trans ht)
    (show n.moved[a.own.1]? = some y from na ▸ hy)]
  erw [e]
  rw [PMF.pure_map, PMF.pure_map, Up.mean_pure]
  refine (h _ _ γ₂ (said (closed (a.less γ) f m₁ y V) (a.less γ) (message s₂ a f (nth u))) l' (mem u) J₂
    (N.tables (later u) rfl ⟨rfl, rfl⟩ Y₂ (sent u _ rfl) (lookup_update N.sums _ _) ?_)).trans_eq
      ((congrArg (fun z => F' ((z, _), l')) (out _ (noted s₂ a f (nth u)) γ₂ l' rfl M.2.2)).symm.trans ?_)
  · show update n.extra a.own.1 (n.extra a.own.1 + V) = _
    rw [N.extra, na]; rfl
  · rw [← sum]; rfl
theorem brief_link (hG : G.Ok) {s₁ : State G} (J : Joined g w s₁ ds p γ l) (N : Noted g w s₁ ds p q γ n l)
    (hC : (w.crowds ds)[C.no]? = some C) (ht : C.t = .batch S key K) (ha : s₁.runs[c]? = some a) (na : a.own.1 = C.no)
    (sh : C.Short a.transcript) (x : Vals)
    (W : ∀ r ∈ (fixed g (State.fastSettle (plainHooks midWide State.ideal) c x (C.brief g a.party a.transcript key) s₁)).support, Well w g r.2 ds) :
    Lows g w ds p q (fixed g (State.fastSettle (plainHooks midWide State.ideal) c x (C.brief g a.party a.transcript key) s₁))
      (onBox G g (State.fastSettle Sim.freeHooks c x (C.brief g a.party a.transcript key) (strip (s₁.down γ l)) n) l) := by
  obtain ⟨st, hd⟩ := brief_cases (g := g) (C := C) (i := a.party) (d := a.transcript) (key := key)
  set P := C.brief g a.party a.transcript key
  have called : (strip (s₁.down γ l)).called g (a.less γ) P = strip ((s₁.called g a P).down γ l) :=
    (strip_foldl ..).trans (congrArg strip (less_foldl _ _ fun k share m => absurd m (st k share)))
  have J' : Joined g w (s₁.called g a P) ds p γ l := joined_same J (grows_called P) (foldl_did_tags _ _).1
  have N' : Noted g w (s₁.called g a P) ds p q γ n l := N.later (grows_called P) (foldl_did_side _ _)
  rw [fixed_brief g (fun _ => rfl) x P s₁ ha] at W ⊢
  rw [sims_brief x P (strip (s₁.down γ l)) (less_get (l := l) ha), called]
  rcases hd with hd | ⟨-, h6, k, hd⟩ <;> rw [hd] at W ⊢
  · exact lows_pure J' N'
  · exact pad_link hG J' N' hC ht ((called_runs ..).symm ▸ ha) na sh h6 x k fun r hr => W _ ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)

omit [Side] in
theorem shorts : Shorts := by
  intro _ G g w s ds p q γ n l x hG W J N hx
  have keep := ((kept_holds G g hG).2 w s ds W).2.2.2 x midWide State.ideal (fits_ideal g)
  have get (c : ℕ) : (strip (s.down γ l)).runs[c]? = (s.runs[c]?).map (·.less γ) := List.getElem?_map
  cases x with
  | fastSign c ts msg x =>
    rw [answer_brief] at keep
    rw [answer_brief, answer_brief, get]
    cases ha : s.runs[c]? with
    | none => exact lows_pure J N
    | some a =>
      rw [ha] at keep
      show Lows _ _ _ _ _ (fixed g (match a.result with | some (some pool) => _ | _ => _))
        (onBox G g ((match a.result with | some (some pool) => _ | _ => _ : Sims G _) n) l)
      dsimp only at keep
      rcases hk : a.result with _ | _ | pool
      · exact lows_pure J N
      · exact lows_pure J N
      rw [hk] at keep
      show Lows _ _ _ _ _ (fixed g (if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _))
        (onBox G g ((if s.Opens a pool ts ∧ a.party ∈ a.transcript.task.signers then _ else _ : Sims G _) n) l)
      dsimp only at keep
      split_ifs at keep ⊢ with ho
      swap
      · exact lows_pure J N
      have hm := List.mem_of_getElem? ha
      obtain ⟨C, hC, F⟩ := W.tidy.runs a hm
      obtain ⟨-, h2, -, S, key, K, ht, k1, k2, k3, k4, -⟩ := F.kept pool hk
      obtain ⟨e, a3, sh⟩ := brief_open (i := a.party) (msg := msg) F.under.1 h2 k1 k2 k3 k4 ho.1.2.2.1
      have wv : (strip (s.down γ l)).briefed c (a.less γ) pool ts msg = strip ((s.briefed c a pool ts msg).down γ l) := by
        simp only [State.briefed, State.down, strip, List.map_append, List.map_set]; rfl
      have up : s.Later (s.briefed c a pool ts msg) := ⟨fun b hb => let ⟨b', h1, h2⟩ := keeps_set ha (a' := a.left pool ts) rfl rfl (fun _ => ⟨_, rfl⟩) b hb
        ⟨b', List.mem_append_left _ h1, h2⟩, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩
      show Lows _ _ _ _ _ (fixed g (State.fastSettle _ _ _ (fastSigning a.transcript.task a.party pool ts msg) _))
        (onBox G g (State.fastSettle Sim.freeHooks _ _ (fastSigning a.transcript.task a.party pool ts msg) _ n) l)
      rw [e] at keep
      rw [e, wv, show (strip (s.down γ l)).runs.length = s.runs.length from List.length_map _]
      exact brief_link (a := a.short ts msg) (s₁ := s.briefed c a pool ts msg) (c := s.runs.length) hG (joined_same J up rfl) (N.later up rfl)
        (W.tidy.at_no hC) ht (briefed_get ..) (W.tidy.no_eq hC).symm ⟨⟨by rw [ht], a3.ge⟩, sh⟩ x keep
  | fastNext c r x =>
    rw [answer_onward] at keep
    rw [answer_onward, answer_onward, show (strip (s.down γ l)).fast.waits = s.fast.waits from rfl, get]
    cases ha : s.runs[c]? with
    | none => exact lows_pure J N
    | some a =>
      cases hw : s.fast.waits.lookup c with
      | none => exact lows_pure J N
      | some k =>
        rw [ha, hw] at keep
        obtain ⟨a', ha', C, hC, ⟨sh, S, key, K, ht, hd⟩, -⟩ := W.shorts.waits c k (pair_of_lookup hw)
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        have u := (W.tidy.fine (W.tidy.at_no hC) (List.mem_of_getElem? ha) (W.tidy.no_eq hC).symm).under.1
        have hon : (strip (s.down γ l)).onward c (a.less γ) r = strip ((s.onward c a r).down γ l) := by
          simp only [State.onward, State.down, strip, List.map_set]; rfl
        have up : s.Later (s.onward c a r) := ⟨keeps_set ha rfl rfl id, fun _ => id, fun _ => id, fun _ _ => id, rfl⟩
        dsimp only [Option.map] at keep ⊢
        rw [brief_next u hd] at keep
        rw [brief_next u hd, hon]
        exact brief_link (a := a.on r) (s₁ := s.onward c a r) (c := c) hG (joined_same J up rfl) (N.waits up rfl)
          (W.tidy.at_no hC) ht (onward_get ha r) (W.tidy.no_eq hC).symm
          ⟨sh.1.of_pre (a.transcript.pre_cons r), (congrArg (·.fast) (Crowd.rep_pre (a.transcript.pre_cons r) sh.1.2 (by decide))).symm.trans sh.2⟩ x keep
  | _ => exact hx.elim nofun nofun
end MoulinHelped.Adaptive.Link
