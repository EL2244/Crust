import Model.PW.LowB
import Model.PW.LowC
/-! The last dealer does no better than its caller over the real pool. -/
namespace E2E.PW.Lo
open Lean.Grind MM Fields Classical Skel Skel.U Skel.Dist Skel.Prog PF2
variable {O : Bytes → Y} {E : Env} {k : FKey} {n : Nat} {s : SD} {l : SL} {t : S3}

theorem job_all : ∀ w, JobSim O E k n w
  | .psi I M => job_psi I M
  | .test I cs => job_test I cs
  | .row _ | .part .. | .encResp .. | .key .. | .chk .. => job_aft trivial
theorem get_snoc {α : Type} {l : List α} {b : Nat} {x : α} (h : l[b]? = some x) (y : α) : (l ++ [y])[b]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

theorem kr_keeps {s : KSt} {q r sh} (h : (k.kr E s q).Supp r) (e : s.e = some sh) : r.2.e = some sh := by
  have z : ∀ {x : KA × KSt}, ¬ (Dist.zero : Dist (KA × KSt)).Supp x := fun ⟨_, m, _⟩ => nomatch m
  cases q <;> simp only [FKey.kr] at h
  · split at h
    · exact absurd h z
    · obtain ⟨w, -, rfl⟩ := supp_map h; exact e
  · rw [if_neg fun c => by rw [e] at c; exact nomatch c.2] at h; exact absurd h z
  · split at h
    · split at h
      · exact absurd h z
      · rw [supp_pure h]; exact e
    · exact absurd h z

attribute [local irreducible] wsOf batchDraw FKey.kr in
theorem step (h : Rel O E k n s l t) : ∀ q, (∀ b V, q ≠ .ready b V) → Sim O E k n s.rd (deal (srcV shownOf) E k n s q) l.m (low E l q) t
  | .hash x, _ => by
    refine sim_ret (a := .y (O x)) h (fun f => ?_) (fun _ _ _ => ?_) rfl
    · simp only [deal, evD_map, evD_up, askH, under_ask, under_ret]
    simp only [low, ev3_ask, fun3, E_run_map, run_liftP, askH, under_ask, under_ret, ev3_ret]
  | .kg q, _ => by
    refine sim_of (k.kr E s.kr q) (fun r => .kg r.1) (fun r => { s with kr := r.2 }) (fun _ => l) (fun r => (t.1, r.2, t.2.2))
      (fun f => ?_) (fun _ _ _ => ?_) fun r m => ⟨⟨h.hs, h.vw, h.bats, h.ret, rfl, h.msgs, h.len, h.cap, ?_⟩, rfl⟩
    · simp only [deal, evD_coin, evD_ret]
    · simp only [low, ev3_ask, fun3, run, E_bind, E_pure, ev3_ret, h.kr]
    · obtain ⟨z, z1, z2, z3, z4⟩ := h.phs
      exact ⟨z, z1, z2, z3, fun x hx => let ⟨B, V, κ, a, a', sh, e, p⟩ := z4 x hx; ⟨B, V, κ, a, a', sh, kr_keeps m e, p⟩⟩
  | .sample f K H xk, _ => by
    simp only [deal]; split
    · exact sim_fail
    · next c =>
      have c := Classical.not_not.1 c
      have hK : 1 ≤ K / 4 := by have := c.2.2.1; omega
      refine sim_of (batchDraw f K) (fun d => .drawn d.sh (wsOf E k ⟨f, K, H, xk, d, fun _ => 0⟩))
        (fun d => { s with bats := s.bats ++ [⟨f, K, H, xk, d, fun _ => 0⟩] }) (fun d => { l with bats := l.bats ++ [pubB f H d.sh] })
        (fun d => ({ t.1 with bats := s.bats ++ [⟨f, K, H, xk, d, fun _ => 0⟩] }, t.2)) (fun g => ?_) (fun _ _ _ => ?_) fun d _ =>
        ⟨⟨?_, h.vw, rfl, h.ret, h.kr, h.msgs, ?_, ?_, ?_⟩, rfl⟩
      · simp only [evD_coin, evD_ret]
      · simp only [low, ev3_ask, fun3, h.bats, h.kr, c, not_true_eq_false, if_false, run, E_bind, E_pure, ev3_ret]
      · refine ⟨by show l.bats ++ _ = _; rw [h.hs.1, List.map_append]; rfl, fun B m => ?_⟩
        rcases List.mem_append.1 m with m | m
        · exact h.hs.2 B m
        · rw [List.mem_singleton.1 m]; exact c.2.2.1
      · have := h.len
        simp only [List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, List.length_cons, List.length_nil] at this ⊢; omega
      · have := c.2.2.2.2.2.2
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
      · obtain ⟨z, z1, z2, z3, z4⟩ := h.phs
        exact ⟨z, z1, z2, z3, fun x hx => let ⟨B, V, κ, a, a'⟩ := z4 x hx; ⟨B, V, κ, get_snoc a _, a'⟩⟩
  | .ready b V, hq => absurd rfl (hq b V)
  | .job b i w, _ => by
    simp only [deal]; split
    · next B x sh hb hr hs =>
      split
      · next hi =>
        have e : l.vw b = some x.1 := by rw [h.vw, hr]; rfl
        have e' : l.bats[b]? = some (pubOf B) := by rw [h.hs.1, List.getElem?_map, hb]; rfl
        simp only [low, e, e']
        exact job_all w s l t b B x.1 x.2 i sh h hb hr hs
      · exact sim_fail
    · exact sim_fail

/-- The keys of the pool, with those of ready batches in their places. -/
noncomputable def fill (rd : Rd) (κ : Kap) (x : Ix2) : List FP :=
  match rd x.1 with | some y => if x.2 ∈ List.range 32 then y.2 x.2 else κ x | none => κ x
theorem fill_agree (rd : Rd) (κ : Kap) : Agree rd (fill rd κ) := fun b V c e x hx => by simp only [fill, e, hx, if_true]
theorem fill_new {rd : Rd} {b : Nat} (h : rd b = none) (V : Views) (c : Nat → List FP) (κ : Kap) :
    fill (E2E.upd rd b (some (V, c))) κ = fill rd (putL (fun x => ((b, x) : Ix2)) (List.range 32) c κ) := by
  funext ⟨b', x⟩
  by_cases e : b' = b
  · subst e
    simp only [fill, E2E.upd, if_true, h]
    split
    · next m => exact (putL_mem _ (fun _ _ e => by cases e; rfl) c κ m).symm
    · next m => exact (putL_not _ c κ fun j hj e => m (by cases e; exact hj)).symm
  · have : putL (fun x => ((b, x) : Ix2)) (List.range 32) c κ (b', x) = κ (b', x) := putL_not _ c κ fun j _ q => e (congrArg Prod.fst q)
    simp only [fill, E2E.upd, e, if_false, this]
theorem Rel.ready (h : Rel O E k n s l t) {b} (h0 : s.rd b = none) (V : Views) (c : Nat → List FP) :
    Rel O E k n { s with rd := E2E.upd s.rd b (some (V, c)) } { l with vw := E2E.upd l.vw b (some V) } t := by
  obtain ⟨z, z1, z2, z3, z4⟩ := h.phs
  refine ⟨h.hs, fun b' => ?_, h.bats, h.ret, h.kr, h.msgs, h.len, h.cap, z, z1, z2, z3, fun x hx => ?_⟩
  · simp only [E2E.upd]; split
    · rfl
    · exact h.vw b'
  · obtain ⟨B', V', κ, a1, a2, a3⟩ := z4 x hx
    exact ⟨B', V', κ, a1, (if_neg fun p => by rw [p, h0] at a2; cases a2).trans a2, a3⟩

attribute [local irreducible] prodF key10 putL evD ev3 deal low fill in
theorem main {α : Type} (g : α → KSt × List Bytes → Rat) (hg : ∀ a m, 0 ≤ g a m) (A : Prog QH AH α) : ∀ s l t, Rel O E k n s l t →
    evD O (A.via (deal (srcV shownOf) E k n) s) l.m (fun r => g r.1.1 (r.1.2.kr, r.1.2.msgs)) ≤
      (pool n).keys.E fun κ => ev3 O E k n (A.via (low E) l) t (fill s.rd κ) fun r => g r.1.1 r.2.1.2 := by
  induction A with
  | ret a => intro s l t h; simp only [via, evD_ret, ev3_ret, ← h.kr, ← h.msgs, PF.E_one (keys_mass n)]; exact Rat.le_refl
  | coin d c ih =>
    intro s l t h
    simp only [via, evD_coin, ev3_coin]
    rw [E_comm]; exact E_mono _ fun x => ih x s l t h
  | ask q c ih =>
    intro s l t h
    simp only [via, evD_bind, ev3_bind]
    have pos : ∀ r : (AH × SL) × S3 × Kap, 0 ≤ ev3 O E k n ((c r.1.1).via (low E) r.1.2) r.2.1 r.2.2 fun r => g r.1.1 r.2.1.2 :=
      fun _ => ev3_nonneg _ _ _ fun _ => hg _ _
    by_cases e : ∀ b V, q ≠ .ready b V
    · exact step h q e _ _ (fill_agree s.rd) _ _ pos fun a s' l' t' r p => p ▸ ih a s' l' t' r
    · obtain ⟨b, V, rfl⟩ : ∃ b V, q = .ready b V := Classical.byContradiction fun z => e fun b V p => z ⟨b, V, p⟩
      have bad := E_nonneg (pool n).keys fun κ => ev3_nonneg (O := O) (E := E) (k := k) (n := n) (low E l (.ready b V)) t (fill s.rd κ) pos
      simp only [deal]; split
      · next B hb =>
        split
        · rw [evD_fail]; exact bad
        · next p =>
          obtain ⟨p1, -⟩ := Classical.not_not.1 p
          simp only [evD_coin, evD_map, evD_fill, low, ev3_ret]
          unfold Pool.keys keyTab
          rw [resample_list (d := (pool n).law) key_massK _ [] (fun x => ((b, x) : Ix2)) (l := List.range 32) List.nodup_range
            fun p m => mem_ix (h.lt hb) (List.mem_range.1 m)]
          refine E_mono _ fun κb => ?_
          simp only [← fill_new p1 V]
          have z := ih (.vec .nil) _ _ t (h.ready p1 V κb)
          unfold Pool.keys at z
          dsimp only at z ⊢
          exact z
      · rw [evD_fail]; exact bad

attribute [local irreducible] tbLaw in
theorem ideal_n (n : Nat) : (fun m q => under O ((rowPool n).ideal (univ Y) m q)) = stI O := by
  funext m q
  rcases q with x | j | ⟨j, s⟩ | ⟨j, s, x⟩ <;> rfl
theorem _root_.E2E.PW.toLow : PW.StLow := fun E k n A O => by
  have r0 : Rel O E k n {} {} ({}, {}, []) :=
    ⟨⟨rfl, fun _ m => nomatch m⟩, fun _ => rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.zero_le _, [], rfl, rfl, rfl, fun _ m => nomatch m⟩
  refine Rat.le_trans (le_of_eq' ?_) (Rat.le_trans (main (fun a m => (under O (finish E k m.1 a m.2)).E ind)
    (fun _ _ => E_nonneg _ ind_nonneg) A _ _ _ r0) (le_of_eq' ?_))
  · rw [idealV, TPool.idealGame, under_map, under_via, ideal_n, play]
    refine (evD_bind ..).trans ?_
    simp only [evD_up]
  · rw [Pool.realGame, under_coin]
    refine E_congr _ fun κ => ?_
    rw [under_map, under_via, prog3]
    show _ = (Prog.run (stR n O) _ κ).E fun a => ind a.1
    rw [E_run_bind]
    simp only [run_liftP]
    refine Eq.trans ?_ (E_run_via (fun3 E k n) (stR n O) (twoOf E A) _ κ
      fun r => (under O (finish E k r.2.1.2.1 r.1 r.2.1.2.2)).E ind).symm
    rw [twoOf, E_run_map]; rfl

end E2E.PW.Lo
