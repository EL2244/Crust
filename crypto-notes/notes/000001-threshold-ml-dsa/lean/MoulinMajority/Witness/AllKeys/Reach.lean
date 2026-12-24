import MoulinMajority.Witness.AllKeys.Pool
import MoulinMajority.Witness.AllKeys.Sim
open Common Moulin.Proof Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys.Witness
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Gauss.Core (support_fixed leaves_any leaves_ite leaves_mono)
open Shared.Gauss.Live (mem_bind mem_pure mem_map mem_lazy)
open Moulin.Proof.Chain (table table_mem full pk0 offset mu0 gv0 coin0 tries0 tries0_y signs0 key_zero any_mem mem_sample image_zero H serve_map' noDraw_mu noDraw_forges forges_true mem_eval ring_left)
open Shared.Gauss.Live (Play script)
variable {α β : Type} {C : Caps}

theorem get_lastS (L : List Seen) (a : Seen) : (L ++ [a])[L.length]? = some a := by simp
theorem set_lastS (L : List Seen) (a b : Seen) : (L ++ [a]).set L.length b = L ++ [b] := by simp
theorem modify_lastS (L : List Seen) (a : Seen) (f : Seen → Seen) : (L ++ [a]).modify L.length f = L ++ [f a] := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.modify] at ih ⊢; exact ih
theorem Thru.map (f : α → β) {q : Prog IdealSigner.Call IdealSigner.Call.Reply α} {st l a st' l'} (u : Thru C q st l a st' l') :
    Thru C (f <$> q) st l (f a) st' l' := Thru.bind (f := fun a => .ret (f a)) u (Thru.pure _ _ _)
theorem CanT.at {κ x st l v st' l'} (t : Thru C (call (IdealSigner.Call.under κ x)) st l (some v) st' l') : CanT C (stepAt κ x) st l v st' l' := t
theorem CanT.key {cls st l n st' l'} (t : Thru C (call (IdealSigner.Call.key cls)) st l (some n) st' l') :
    CanT C (.mk (call (IdealSigner.Call.key cls))) st l n st' l' := t
theorem bare_of {p : OptionT (Prog IdealSigner.Call IdealSigner.Call.Reply) Box.Output}
    (c : ∃ o st' lf, CanT C p ([], fun _ => none) [] o st' lf ∧ true ∈ (fixed table (verdict o lf)).support) :
    0 < forging C ((toBare C).run fun _ => (·.getD ⟨none, []⟩) <$> p.run) :=
  let ⟨_, _, _, c, v⟩ := c; forging_pos (Thru.map _ c) v
theorem omega_last {L : List Seen} {κ sn set l ω l'} (hκ : L.length = κ)
    (m : (some ω, l') ∈ (fixed table (box (bare C) (.under κ (.seed 0)) l)).support) :
    Thru C (call (IdealSigner.Call.under κ (.seed 0))) (L ++ [sn], set) l (some ω) (L ++ [{ sn with rho := rhoOf ω }], set) l' := by
  subst hκ
  have := thru_omega (C := C) (st := (L ++ [sn], set)) m
  rwa [modify_lastS] at this
theorem opens_last {L : List Seen} {κ sn set l b Tz l'} (hκ : L.length = κ)
    (m : (some (b, Tz), l') ∈ (fixed table (box (bare C) (.under κ .publish) l)).support)
    (hl : Lives b Tz) : Thru C (call (IdealSigner.Call.under κ .publish)) (L ++ [sn], set) l (some (b, Tz))
      (L ++ [{ sn with live := some (⟨sn.rho, 0, high (Moulin.Proof.reduced Tz)⟩, Moulin.Proof.reduced Tz) }], set) l' := by
  subst hκ
  have := thru_opens (C := C) (st := (L ++ [sn], set)) m (get_lastS L sn) hl
  rwa [set_lastS] at this
theorem use_last {L : List Seen} {sn set l u pk T x} (hk : sn.live = some (pk, T)) (hr : Room C ((L ++ [sn]).map (·.attempts)) u)
    (m : some x ∈ (fixed g0 (simulate C sn.cls.row pk T u (sn.attempts, set))).support) :
    Thru C (call (IdealSigner.Call.under L.length (.use u))) (L ++ [sn], set) l (some x.1) (L ++ [{ sn with attempts := x.2.1 }], x.2.2) l := by
  have := thru_use (C := C) (st := (L ++ [sn], set)) (l := l) (get_lastS L sn) hk hr m
  rwa [set_lastS] at this

theorem one_try_bare (cls : Moulin.Proof.Class) (L : List Seen) (set : Chain.Cover) (l : List KeyState) (hlen : l.length = L.length)
    (hl : l.length < C.keys) (hset : Full set) (rb : (L.map (·.attempts.blocks.length)).sum < C.blocks)
    (ro : (L.map (·.attempts.mus.length)).sum < C.opens) (hb : 0 < C.blocks) (ho : 0 < C.opens) :
    ∃ u st' l', CanT C (oneAttempt cls L.length offset) (L, set) l u st' l' ∧ ∃ sn k set', st' = (L ++ [sn], set') ∧
      l' = l ++ [k] ∧ sn.attempts.blocks.length = 1 ∧ sn.attempts.mus.length = 1 ∧ Full set' ∧ k.live = some (pk0, 0) := by
  unfold oneAttempt
  refine CanT.then (.discard (CanT.key (thru_key (ans_key (C := bare C) cls hl zero_key)))) ?_
  refine CanT.then (.discard (CanT.at (thru_move1 (ans_len hlen (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩))))) ?_
  refine CanT.then (.discard (CanT.at (omega_last rfl (ans_len hlen (does_omega rfl))))) ?_
  refine CanT.then (.discard (CanT.at (opens_last rfl (ans_len hlen (does_opens rfl rfl rfl)) Chain.lives_zero))) ?_
  obtain ⟨τ, hτ, m1⟩ := sim_block (C := C) cls.row ⟨rhoOf 0, 0, high (Moulin.Proof.reduced 0)⟩ (Moulin.Proof.reduced 0) offset set hb
  refine CanT.then (.discard (CanT.at (use_last rfl (by simp [Room]; simpa [Function.comp_def] using rb) m1))) ?_
  obtain ⟨w, mu, Z, p, set2, f2, pc, m2⟩ := sim_next1 (C := C) cls.row ⟨rhoOf 0, 0, high (Moulin.Proof.reduced 0)⟩ (Moulin.Proof.reduced 0)
    ⟨[(0, τ)], []⟩ (τ 0) set (by simp [Attempts.get]) hτ (by simpa using ho) hset
  refine CanT.then (.discard (CanT.at (use_last rfl (by simp [Room]; simpa [Function.comp_def] using ro) m2))) ?_
  refine CanT.then (.discard (CanT.at (use_last rfl trivial (sim_next2 (C := C) cls.row ⟨rhoOf 0, 0, high (Moulin.Proof.reduced 0)⟩
    (Moulin.Proof.reduced 0) _ { τ 0 with y := Z, stage := .opened mu w (some p) } mu w (some p) set2
    (by simp [Attempts.get, Attempts.put]) rfl)))) ?_
  obtain ⟨v, m4⟩ := sim_next3 (C := C) cls.row ⟨rhoOf 0, 0, high (Moulin.Proof.reduced 0)⟩ (Moulin.Proof.reduced 0)
    (({ ((⟨[(0, τ)], []⟩ : Box.Attempts).put 0 0 { τ 0 with y := Z, stage := .opened mu w (some p) }) with mus := [mu] } :
      Box.Attempts).put 0 0 { τ 0 with y := Z, stage := .gated mu w (some p) 0 0 })
    { τ 0 with y := Z, stage := .gated mu w (some p) 0 0 } mu w p 0 set2
    (by simp [Attempts.get, Attempts.put]) rfl pc
  exact ⟨_, _, _, .discard (CanT.at (use_last rfl trivial m4)), _, _, _, rfl, rfl,
    by simp [Attempts.put], by simp [Attempts.put], f2, rfl⟩

theorem tries_bare : 0 < forging (pair 2 2) ((toBare (pair 2 2)).run (twoAttempts offset)) := by
  obtain ⟨_, _, _, c0, sn0, k0, s0, rfl, rfl, b0, m0, f0, -⟩ := one_try_bare (C := pair 2 2) .c32 [] (fun _ => none) [] rfl
    (by decide) full_none (by simp [pair]) (by simp [pair]) (by decide) (by decide)
  obtain ⟨_, _, _, c1, sn1, k1, s1, rfl, rfl, -, -, -, l1⟩ := one_try_bare (C := pair 2 2) .c128 ([] ++ [sn0]) s0 ([] ++ [k0]) rfl
    (by simp [pair]) f0 (by simp [pair, b0]) (by simp [pair, m0]) (by decide) (by decide)
  exact bare_of ⟨_, _, _, c0.bind (c1.bind (.pure _ _ _)), guess_true rfl l1⟩
theorem does_dead' {C : Caps} {k : KeyState} {rid D ω Xi} (h : k.runs.lookup 0 = some ⟨rid, D, some ω, Xi⟩)
    (h' : k.shown = none) (s : k.s = keyOf signsD) : Does C .publish k
      (bits k.cls.row (keyOf signsD), Moulin.Proof.opened 0 (keyOf signsD) 0)
      { k with shown := some (0, Moulin.Proof.opened 0 (keyOf signsD) 0), live := none } := by
  have := does_dead (C := C) h h' s
  simp only [s] at this ⊢; exact this
theorem after_dead_bare {sn : Seen} {k : KeyState} {set : Chain.Cover} (hs : sn.attempts = ⟨[], []⟩) (hset : Full set) :
    ∃ o st' lf, CanT (pair 1 1) (oneAttempt .c32 1 offset >>= fun _ => pure (⟨none, [(1, 0)]⟩ : Box.Output)) ([sn], set) [k] o st' lf ∧
      true ∈ (fixed table (verdict o lf)).support := by
  obtain ⟨_, _, _, c1, sn1, k1, s1, rfl, rfl, -, -, -, l1⟩ := one_try_bare (C := pair 1 1) .c32 [sn] set [k] rfl (by simp [pair])
    hset (by simp [pair, hs]) (by simp [pair, hs]) (by decide) (by decide)
  exact ⟨_, _, _, c1.bind (.pure _ _ _), guess_true rfl l1⟩
theorem dies_bare : 0 < forging (pair 1 1) ((toBare (pair 1 1)).run (dies offset)) := by
  unfold dies; refine bare_of ?_
  refine CanT.then (.discard (CanT.key (thru_key (ans_key (C := bare (pair 1 1)) (l := []) .c32 (by decide) keyD_mem)))) ?_
  refine CanT.then (.discard (CanT.at (thru_move1 (ans_len (by rfl) (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩))))) ?_
  refine CanT.then (.discard (CanT.at (omega_last (L := []) rfl (ans_len (by rfl) (does_omega rfl))))) ?_
  refine CanT.then (CanT.at (thru_dead (ans_len (by rfl) (does_dead' rfl rfl rfl)) (get_lastS [] _) (dies_at _))) ?_
  rw [if_neg (dies_at _)]
  exact after_dead_bare rfl full_none
theorem Thru.script_cons {c : (x : IdealSigner.Call) × x.Reply} {L : Play IdealSigner.Call.Reply} {st l r st' l' rest st'' l''}
    (u : Thru C (Common.call c.1) st l r st' l') (v : Thru C (script L) st' l' rest st'' l'') :
    Thru C (script (c :: L)) st l (⟨c.1, r⟩ :: rest) st'' l'' := Thru.bind u (Thru.map _ v)
theorem Thru.sthen {c : (x : IdealSigner.Call) × x.Reply} {L : Play IdealSigner.Call.Reply} {st l r st' l'} {P : St → List KeyState → Prop}
    (u : Thru C (Common.call c.1) st l r st' l') (v : ∃ rest st'' l'', Thru C (script L) st' l' rest st'' l'' ∧ P st'' l'') :
    ∃ rest st'' l'', Thru C (script (c :: L)) st l rest st'' l'' ∧ P st'' l'' :=
  let ⟨_, _, _, w, x⟩ := v; ⟨_, _, _, Thru.script_cons u w, x⟩
theorem wins_bare (forgery : Bool) : 0 < forging (pair 1 1)
    ((toBare (pair 1 1)).run fun _ => (fun _ => winOut forgery) <$> script (⟨.ora (.h []), full⟩ :: opening2)) := by
  obtain ⟨_, _, _, t, v⟩ : ∃ rest st'' l'', Thru (pair 1 1) (script (⟨.ora (.h []), full⟩ :: opening2)) ([], fun _ => none) []
      rest st'' l'' ∧ true ∈ (fixed table (verdict (winOut forgery) l'')).support := by
    refine Thru.sthen (thru_h rfl) ?_
    refine Thru.sthen (thru_key (ans_key (C := bare (pair 1 1)) (l := []) .c32 (by decide) zero_key)) ?_
    refine Thru.sthen (thru_key (ans_key (C := bare (pair 1 1)) .c32 (by simp [pair, bare]) zero_key)) ?_
    refine Thru.sthen (thru_move1 (ans_len (by rfl) (does_move1 ⟨rfl, Nat.zero_le _, .inl rfl⟩))) ?_
    refine Thru.sthen (omega_last (by rfl) (ans_len (by rfl) (does_omega rfl))) ?_
    refine Thru.sthen (opens_last (by rfl) (ans_len (by rfl) (does_opens rfl rfl rfl)) Chain.lives_zero) ?_
    exact ⟨_, _, _, Thru.pure _ _ _, win_true forgery rfl rfl rfl⟩
  exact forging_pos (Thru.map _ t) v
end MoulinMajority.AllKeys.Witness
