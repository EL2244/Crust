import Graupel.Adaptive.Quantum.Proof.Tools
/-! # The gate's keys are drawn late, against calls in superposition -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Common (Layer Nothing Gains Sends onBelow)
open Graupel.Proof.Sign (eSeed)
open Graupel.Proof.Whole (sided costs_map costs_call)

/-! ## The box -/
namespace Gate
section
variable {Q α : Type} {R : Q → Type}
/-- A program as code of a layer with no private oracle. -/
def up (p : Prog Q R α) : Prog (Q ⊕ Empty) (Two R Nothing) α := p.via fun x => call (Sum.inl x)
theorem aside_up (ν : (e : Empty) → PMF (Nothing e)) (p : Prog Q R α) : aside ν (up p) = p := by
  have all (p : Prog Q R α) : ∀ T, Prod.fst <$> (up p).serve (keeps ν) T = p := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw d k ih => exact fun T => congrArg _ (funext fun b => ih b T)
    | ask x k ih => exact fun T => congrArg _ (funext fun r => ih r T)
  exact all p _
theorem calls_up {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (h : Law.Calls c p n) : Law.Calls (onBelow c) (up p) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw d k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
/-- The caller of the games on hidden keys, as a layer. -/
def middle : Layer Unit Call.Reply Bool Unit (Keyed.Call.Reply (N := Key) (fun _ : Rest => Opener) may) Bool :=
  ⟨Mid, Empty, Nothing, fun e => e.elim, fun _ => pure ((), .start, fun _ => none), fun x m => up (mid x m),
    fun b m => pure (b && !m.1.bad)⟩
theorem run_middle (B : Caller Call.Reply) : middle.run B = caller B := funext fun _ => by
  have all (p : Prog Call Call.Reply Bool) : ∀ m, p.serve middle.host m = up (p.serve mid m) := by
    induction p with
    | ret a => exact fun _ => rfl
    | draw d k ih => exact fun m => congrArg _ (funext fun b => ih b m)
    | ask x k ih =>
      intro m
      show up (mid x m) >>= (fun r => (k r.1).serve middle.host r.2) = up (mid x m >>= fun r => (k r.1).serve mid r.2)
      exact (congrArg _ (funext fun r : x.Reply × Mid => ih r.1 r.2)).trans (Common.via_bind ..).symm
  refine Eq.trans ?_ (aside_up middle.ν (caller B ()))
  show aside middle.ν ((B ()).serve middle.host ((.start, fun _ => none) : Mid) >>= fun r => middle.last r.1 r.2) = _
  exact congrArg (aside middle.ν) ((congrArg (· >>= fun r => middle.last r.1 r.2) (all _ _)).trans (Common.via_map ..).symm)
theorem middle_profile : middle.Profile Call.isAsk asks id := by
  rintro x s hx
  cases x <;> try cases hx
  exact ⟨call (Sum.inl (Keyed.Call.ask ..)), rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
theorem middle_own {B : Caller Call.Reply} {k : ℕ} (h : Law.Calls Call.isSend (B ()) k) :
    middle.Own Call.isAsk (onBelow asks) B (56 * k) := by
  have mine (p : Prog Call Call.Reply Bool) : ∀ s k, Law.Calls Call.isSend p k → middle.Mine Call.isAsk (onBelow asks) p s (56 * k) := by
    induction p with
    | ret a => exact fun _ _ _ => trivial
    | draw d f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u
      by_cases hx : Call.isAsk x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · have c := calls_up (calls_mid x s)
        have u1 := u.1
        simp only [hx, Bool.toNat_false, zero_add] at c
        exact (if_neg hx).mpr (Law.spends_of_calls c (by omega) fun r m l => Pass.mine_mono (ih r.1 r.2 _ (u.2 _)) (by omega))
  exact fun _ => mine _ _ _ h
/-- A key is hidden until its last value is shown, for a caller with gains v that sends k messages. -/
theorem near (B : Caller Call.Reply) (v : Gains) (k : ℕ) (a : v.Bounds Call.isAsk B) (b : Law.Calls Call.isSend (B ()) k) :
    Near (real.chance B) (late.chance B) (v.hideX 1 (56 * k) eSeed) (v.hideE 1 (56 * k) eSeed) := by
  have g := (Pass.passes _ _ _ _ _ _ _ _ middle _ _ _ middle_profile).1 ⟨(.start, fun _ => none)⟩ B v _ (middle_own b) a
  rw [run_middle] at g
  have h := keysApart Key Handle Rest (fun _ => Opener) may (fun _ => unif Opener) (caller B) (v.under id (56 * k))
    (fun _ _ _ u v => u.trans v.symm) (by convert g using 2 with x; cases x <;> rfl)
  have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  simp only [Gains.under, id, zero_add, one_mul, c] at h
  exact (Real.sqrt_le_sqrt (early_le B)).trans (h.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (late_le B) _)) _))
end Gate

namespace Wide.Steady
open Entry
variable {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)

/-! ## The counts -/
theorem gated_profile {o : Gate.Call → Bool} (h : ∀ d i κ a, o (.ask d i κ a)) :
    (gated F n N rel).Profile Call.isOra o (max · 1) :=
  vault_profile F n N rel fun P m _ _ z k => weigh_oracle P m (fun _ => weigh_cell (le_max_right ..))
    (fun _ _ => weigh_cell (le_max_right ..)) (fun _ => weigh_cell (le_max_right ..)) (fun _ _ _ _ => weigh_below (h ..) (le_max_left ..))
    (fun _ _ => weigh_cell (le_max_right ..)) (fun _ x => by
      rcases x with _ | _ | _
      exacts [weigh_map _ (weigh_cell (le_max_right ..)), trivial, weigh_cell (le_max_right ..)]) z
theorem gated_own (c : Gate.Call → Bool) (b : ℕ) (edge : ∀ e, c (.edge e) = false) (free : ∀ d i a o, c (.free d i a o) = false)
    (send : ∀ d i P I r, (c (.send d i P I r)).toNat ≤ b) {B : Caller E} {m : ℕ} (h : Sends Call.isOra B m) :
    (gated F n N rel).Own Call.isOra (onBelow c) B (b * m) := by
  refine (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m h).2.2 (11 * 0 + b * m) _ (by omega) ?_
  exact vault_own F n N rel (w := sided (fun x => (c x).toNat) 0) (c := onBelow c) (by rintro (_ | _) <;> exact le_rfl)
    ⟨0, 1, 0, 0, b, 0, 0⟩ (fun k _ _ _ n => k ≤ n) (fun _ _ _ _ => still_of (costs_table _))
    (fun P κ => follows P κ (plain P κ tools).gate (fun _ _ _ _ _ => costs_map (costs_map (costs_call _ (Bool.toNat_le _))))
      (fun e => by simp [edge]) (fun _ _ _ _ => by simp [free]) send)
    (fun _ _ _ e => moves_of (costs_map (costs_call _ (by simp [edge])))) (a := 0) (b := 0) (p := b)
    (fun _ _ _ => goes_of (by exact trivial)) (fun _ _ _ => goes_of (by exact trivial)) (by simp) (fun _ => le_rfl) h

/-! ## The entry into the games on commitments -/
section
variable {P : Setting E} {m : Memory E} {s : Gate.State} (κ : Dealt)
theorem st_ask (d i k a) : St P m s (call (Sum.inl (Gate.Call.ask d i k a))) (s.ask (fun z => table (.gate z)) d i k a) := fun _ w l => by
  have := j.map (f := Prod.fst) (f' := Prod.fst) (post := fun a b w => a = b ∧ Link P m s w)
    (leaves_right (L := fun b => b.2 = s) (j_gate (.ask d i k a) l) (leaves_map _ fun _ => rfl)) fun _ _ _ e => ⟨e.2.1, e.1 ▸ e.2.2⟩
  simpa only [tools, Gate.lateHost, Functor.map_map, id_map'] using this
theorem j_step (x : Call E) (v : Cache) {w} (l : Link P m s w) {q : Extra RL E Unit} {q' : Extra RR E Gate.State}
    (e : q = .only fun _ _ v =>
      { up := gatedTools.up, commit st o := gatedTools.seal (st, o), coin := gatedTools.toss
        gate d i κ a := call (Sum.inl (Gate.Call.ask d i κ a)), other := gatedTools.other
        shown := shownBy (fun z => table (.pad z)) v })
    (e' : q' = .only fun _ s v =>
      { up z := box (.ora (.inl z)), commit st o := box (.ora (.inr (st, o))), coin p := table (.coin p)
        gate d i κ a := s.ask (fun z => table (.gate z)) d i κ a, other k x := table (.prf k x)
        shown := shownBy (fun z => table (.pad z)) v }) :
    j.J w (serve P (plain P κ tools) q x (m, (), v)) (serve P (sealing P κ) q' x (m, s, v))
      fun a b w => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2 ∧ Link P a.2.1 b.2.2.1 w := by
  subst e e'
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    rename_i z
    refine j.map (mid := fun a b w => a = b ∧ Link P m s w) ?_ fun _ _ _ e => ⟨e.1, rfl, rfl, e.2⟩
    rcases z with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | ⟨k, x⟩
    any_goals first | exact st_up _ 0 w l | exact st_coin _ 0 w l | exact (st_seal _).map _ 0 w l | exact st_ask _ _ _ _ 0 w l
    simp only [Reads.oracle]
    split_ifs with e
    swap; · exact st_prf _ _ 0 w l
    rcases x with _ | _ | ⟨i, t, u, x⟩
    · exact (st_pad _).map _ 0 w l
    · exact j.ret ⟨rfl, l⟩
    · cases u
      case coinOpener | wOpener =>
        dsimp only
        cases q : m.owner P _; exacts [st_look (open_look l.1 q e) 0 w l, j.ret ⟨rfl, l⟩]
      all_goals dsimp only; refine st_read i t _ x ?_ 0 w l; exact ⟨nofun, nofun⟩
  rw [serve_message _ _ _ hx, serve_message _ _ _ hx]
  refine j.bind (mid := fun _ b w' => b = s ∧ w' = w) (j.ret ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine j.bind (leaves_post (j_serve κ x l) (serve_step _ _ x m ())) ?_
  rintro ⟨y, m', _⟩ ⟨_, _, s'⟩ w ⟨st, rfl, rfl, r⟩
  refine j.bind (mid := fun _ b w' => b = s' ∧ w' = w) (j.ret ⟨rfl, rfl⟩) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine j.map (mid := fun a b w' => a.2 = b.2 ∧ Link P m' b.1 w') ?_ fun _ _ _ e => ⟨rfl, rfl, e.1, e.2⟩
  split_ifs
  · exact gather_follows (j := j) (Rel := fun _ _ _ s w => Link P m' s w) (fun _ e _ _ _ _ r => j_gate (.edge e) r) m' 0 _ _ _ v _ (r st)
  · exact j.ret ⟨rfl, r st⟩
end
theorem gate_entry (h : 1 ≤ n) (B : Caller E) :
    Gate.late.chance ((gated F n N rel).run B) ≤ (Commit.real _).chance ((committed F n N rel).run B) := by
  have e1 := chance_joint (fun _ : Gate.Cell => unif Opener) (gated F n N rel) (Gate.lateHost call) .start
    (fun b _ => b && @decide True (propDecidable _)) B
  have e2 := chance_joint (laws S.νO fun _ => unif (Commit.Value S)) (committed F n N rel) (Commit.realHost S) (fun _ => .new) (fun b _ => b) B
  rw [Gate.late, Hop.box, e1, Commit.real, e2]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top ((avg_le_avg fun _ _ => by unfold indB; split_ifs <;> simp).trans
    (Hops.Tool.Hyb.avg_const _ 1).le)) ?_
  let Both (a : Dealt × Memory E × Unit × Cache) (b : Dealt × Memory E × Gate.State × Cache) (w : WL × WR) : Prop :=
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.2 = b.2.2.2 ∧ Link (setting F n N a.1) a.2.1 b.2.2.1 w
  have first : j.J ((fun _ => none, .start, fun _ => none), fun _ => none, fun _ => .new, fun _ => none) ((gated F n N rel).first ())
      ((committed F n N rel).first ()) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    have s := Judge.Still.start (j := j) (T := fun _ w => ∀ T : Table, Link ⟨F, n, N, T⟩ .start .start w) (fun _ _ _ _ r => r)
      (fun z => still_family ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩ (readL _ (by nofun)) (readTop z) (fun _ => open_plain (by nofun)) _) 0 _
      fun _ => link_start h
    refine j.map (mid := fun a b w => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1 = b.2.2.1 ∧ Link (setting F n N a.2.1) a.2.2.1 b.2.2.2 w)
      (j.bind s ?_) fun _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, rfl, r.2.2.2⟩
    rintro κ _ w ⟨rfl, r⟩
    exact j.draw _ fun a _ => j.ret ⟨rfl, rfl, rfl, r _⟩
  have host (x a b w) (r : Both a b w) :
      j.J w ((gated F n N rel).host x a) ((committed F n N rel).host x b) fun a b w => a.1 = b.1 ∧ Both a.2 b.2 w := by
    obtain ⟨κ, m, s, v⟩ := a; obtain ⟨_, _, s', _⟩ := b; obtain ⟨rfl, rfl, rfl, r⟩ := r
    exact j.map (j_step κ x v r rfl rfl) fun _ _ _ r => ⟨r.1, rfl, r.2⟩
  have last (o a b w) (r : Both a b w) : j.J w ((gated F n N rel).last o a) ((committed F n N rel).last o b) fun b b' _ => b = b' := by
    obtain ⟨κ, m, s, v⟩ := a; obtain ⟨_, _, s', _⟩ := b; obtain ⟨rfl, rfl, rfl, r⟩ := r
    exact j.map (Judge.Still.forges less st_up _ o _ 0 w r) fun _ _ _ r => r.1 ▸ rfl
  refine j.bind (post := fun b b' _ => b = b') first (fun a b w r => ?_) _ _ fun a b e => ?_
  · rw [← r.1]
    exact j.bind (Judge.serve host (B a.1) a.2 b.2 w r.2) fun a b w r => by rw [← r.1]; exact last a.1 a.2 b.2 w r.2
  · simp only [show a.1 = b.1 from e, decide_true, Bool.and_true, le_refl]
theorem gates : Gates := fun _ F n N rel B h _ _ v m _ gains sends => by
  have g := (Pass.passes _ _ _ _ _ _ _ _ (gated F n N rel) _ _ _ (gated_profile F n N rel (o := Gate.Call.isAsk) fun _ _ _ _ => rfl)).1
    ⟨(((lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some, 0), .start, (), 0)⟩ B v _
    (gated_own F n N rel _ 0 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) sends) gains
  have own := gated_own F n N rel (fun x => !!Gate.Call.isSend x) 1 (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl) sends
  have c := Pass.sends_layer (gated_profile F n N rel (o := fun x => !Gate.Call.isSend x) fun _ _ _ _ => rfl) own ()
  simp only [Bool.not_not, one_mul] at c
  have near := Gate.near _ _ m g c
  simp only [Gains.under, max_self, zero_mul, mul_zero, add_zero] at near
  exact near.trans (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left (gate_entry F n N rel h B) _)) _)
end Wide.Steady
end Graupel.Falls
