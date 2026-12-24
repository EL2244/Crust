import Refine.Nunatak.Proof.Whole.Calm
import Refine.Nunatak.Proof.Game.Act
/-! # The calls of signing in the game with real batches -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 B64 PairKey hiddenKey RState RandState Seed Part toCap toCount verifierPiece
  Body View RAsk Bad Hook records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest Sim Listed Alive)
open nunatak (Abort)
open Refine.Nunatak.Code (relayStep Step steps act value said Firm Alike Called StepMatched act_fixed leaves_serve leaves_mono)

variable {α β : Type}
theorem sim_and {γ : Type} {R : α → γ → Prop} {Bad P} {p q} (h : Sim R Bad p q) (l : Leaves P q) :
    Sim (fun a b => R a b ∧ P b) Bad p q := by
  induction h with
  | ret r => exact .ret ⟨r, l⟩
  | draw _ _ ih => exact .draw _ fun x => ih x (l x)
  | bad b => exact .bad b
theorem sim_left {γ : Type} {R : α → γ → Prop} {Bad} {a q} (h : Sim R Bad (pure a) q) : Sim (fun x b => x = a ∧ R x b) Bad (pure a) q := by
  generalize e : (pure a : world.Prog α) = p at h
  cases h with
  | ret r => cases e; exact .ret ⟨rfl, r⟩
  | draw => cases e
  | bad b => exact .bad b
theorem sim_map {γ δ : Type} {R : α → γ → Prop} {R' : α → δ → Prop} {Bad Bad'} {p q} (h : Sim R Bad p q) (f : γ → δ)
    (ok : ∀ a b, R a b → R' a (f b)) (stay : ∀ b, Bad b → Bad' (f b)) : Sim R' Bad' p (f <$> q) := by
  have := h.bind (f := pure) (g := fun b => pure (f b)) (fun a b r => .ret (ok a b r)) stay
  rwa [_root_.bind_pure, bind_pure_comp] at this
theorem value_some {r : Result α} {a} (h : value r = some a) : r = ok a := by
  unfold value at h
  split at h
  · rename_i e; cases h; exact e.choose_spec
  · cases h

/-! ## The records keep their values -/

theorem forall₂_get {γ : Type} {R : γ → γ → Prop} {l l' : List γ} (h : List.Forall₂ R l l') (j : ℕ) :
    (∀ a ∈ l[j]?, ∃ b ∈ l'[j]?, R a b) ∧ ∀ b ∈ l'[j]?, ∃ a ∈ l[j]?, R a b := by
  induction h generalizing j with
  | nil => simp
  | cons r _ ih => cases j <;> simp_all
theorem firm_ground (Y : Scene) (z M link) : Firm (Ground Y z M link) := by
  intro st st' h a
  have n := forall₂_get a.nonces
  have t := forall₂_get a.attempts
  refine ⟨h.listed.alike a, h.settled, h.index, fun sid hs => ?_, fun r hr rq hq sid hs x y => ?_, fun y hy => ?_,
    fun r hr i o ho => ?_⟩
  · obtain ⟨rq, m, s⟩ := h.seeds sid hs
    refine ⟨rq, m, s.plan, s.link, a.batches ▸ s.batch, fun j hj => ?_, fun j hj => ?_⟩
    · obtain ⟨k, hk, e⟩ := s.nonces j hj
      obtain ⟨k', hk', same⟩ := (n _).1 k hk
      exact ⟨k', hk', by simpa only [same.2.1] using e⟩
    · obtain ⟨k, hk, e⟩ := s.attempts j hj
      obtain ⟨k', hk', same⟩ := (t _).1 k hk
      exact ⟨k', hk', by simpa only [same.2.2.1, same.2.2.2.1, same.2.2.2.2.2.1] using e⟩
  · have g := h.agrees r hr rq hq sid hs x y
    obtain ⟨P, hP, τ, hτ, b, d⟩ := g.tags
    refine ⟨g.ended, ⟨P, hP, τ, hτ, a.batches ▸ b, fun j hj k' hk' => ?_⟩, fun j hj k' hk' => ?_, fun j hj k' hk' => ?_⟩
    · obtain ⟨k, hk, same⟩ := (t _).2 k' hk'
      rw [same.2.2.2.2.2.2]; exact d j hj k hk
    · obtain ⟨k, hk, same⟩ := (n _).2 k' hk'
      rw [same.2.2]; exact g.rounding j hj k hk
    · obtain ⟨k, hk, same⟩ := (t _).2 k' hk'
      rw [same.2.2.2.2.1]; exact g.masked j hj k hk
  · obtain ⟨s, k, hk, e⟩ := h.kept y hy
    obtain ⟨k', hk', same⟩ := (n _).1 k hk
    exact ⟨s, k', hk', by simpa only [same.1, same.2.2] using e⟩
  · obtain ⟨s, k, hk, e⟩ := h.old r hr i o ho
    obtain ⟨k', hk', same⟩ := (n _).1 k hk
    exact ⟨s, k', hk', by simpa only [same.1, same.2.2] using e⟩

/-! ## What a call of signing does to a party -/

/-- Signing leaves the names seen alone, and keeps the batch in work or gives it up. -/
def Passed (D : Calling) (x x' : nunatak.party.Party) : Prop :=
  x'.seen = x.seen ∧ (x'.preparing = x.preparing ∨ x'.preparing = none) ∧ (Reached D x → Reached D x')
/-- The parties after a move. -/
def Follow (D : Calling) (s s' : Code.State) : Prop := ∀ q, match s'.party q with
  | none => s.party q = none
  | some x' => ∃ x ∈ s.party q, Passed D x x'
theorem Follow.refl (D s) : Follow D s s := fun q => by
  split <;> rename_i e
  exacts [e, ⟨_, e, rfl, .inl rfl, id⟩]
theorem follow_act {D c p msg takes} {s : Code.State} {f : _ → Result (Except Abort α × _)}
    (h : Honest c p → ∀ x ∈ s.party p, ∀ e x' l, f x = ok (e, x', l) → Passed D x x') : Follow D s (act c p msg takes s f).2 := by
  unfold act
  split
  · exact .refl D s
  · rename_i x hx
    split
    · exact .refl D s
    · split
      · exact Follow.refl D s
      · rename_i hp _ e x' l v
        intro q
        by_cases d : q = p
        · subst d; simp only [update_self]; exact ⟨x, hx, h hp x hx e x' l (value_some v)⟩
        · simp only [update_of_ne d]; exact Follow.refl D s q
theorem ok_inj {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h
theorem follow_steps [X : nunatak.Ext] {O K c G D} (P : Called O K) (S : D.Signs X) {s N st} (I : Code.Inv O c K G s N st)
    (m : Step) (short : long m = none) : Follow D s (steps c m s).2 := by
  have calls (p) (hp : Honest c p) (x) (hx : x ∈ s.party p) := P p c x N st ((I.holds p hp).tracks hx).2
  cases m with
  | sign p roles ctx msg width =>
    have := follow_act (D := D) (c := c) (p := p) (msg := formatted (bytes ctx.val) (bytes msg.val)) (takes := Code.flying) (s := s)
      (f := fun x => do
        let (r, x) ← nunatak.party.Party.sign x roles ctx msg width
        ok (said (bytes ·.val) r, x, s.approvals p))
    simp only [steps]
    split
    · exact .refl D s
    · replace this := this fun hp x hx e x' _ run => by
        obtain ⟨⟨r, y⟩, a, k⟩ := WP.spec_imp_exists ((calls p hp x hx).sign roles ctx msg width (by omega))
        simp only [a, bind_tc_ok] at run
        cases ok_inj run
        exact ⟨k.1.2.2.2, .inl k.2.1, fun r => .sign S r (by omega) a⟩
      split
      exacts [this, this]
  | signing p reply =>
    simp only [steps]
    split
    · exact .refl D s
    · refine follow_act fun hp x hx e x' _ run => ?_
      obtain ⟨⟨r, y⟩, a, k⟩ := WP.spec_imp_exists ((calls p hp x hx).signing reply (by omega))
      simp only [a, bind_tc_ok] at run
      cases ok_inj run
      exact ⟨k.1.2.2.2, .inl k.2.1, fun r => .signing S r (by simpa [long, Short] using short) a⟩
  | approve p roles ctx msg =>
    simp only [steps]
    split
    · exact .refl D s
    · refine follow_act fun hp x hx e x' _ run => ?_
      obtain ⟨r, a, -⟩ := WP.spec_imp_exists ((calls p hp x hx).approve roles ctx msg (by omega))
      simp only [a, bind_tc_ok] at run
      cases ok_inj run
      exact ⟨rfl, .inl rfl, id⟩
  | cosign p k incoming =>
    simp only [steps]
    split
    · exact .refl D s
    · rename_i y hy
      split
      · exact .refl D s
      · refine follow_act fun hp x hx e x' _ run => ?_
        have h := I.holds p hp
        have len := (h.approvals.2 y (List.mem_of_getElem? hy)).1
        obtain ⟨⟨r, x₁, y₁⟩, a₁, same, pr, -, _, N', st', -, -, T, -⟩ := WP.spec_imp_exists
          ((calls p hp x hx).cosign k y incoming (by omega) len (by rw [← h.approvals.1, List.getElem?_map, hy]; rfl))
        obtain ⟨x₂, a₂, f⟩ := WP.spec_imp_exists (P p c x₁ N' st' T).forget
        have a : nunatak.party.Party.cosign x y incoming = ok (r, x₂, y₁) := by
          rw [(calls p hp x hx).cosignForgets, a₁, bind_tc_ok]
          show (nunatak.party.Party.forget x₁ >>= fun x => ok (r, x, y₁)) = _
          rw [a₂, bind_tc_ok]
        simp only [a, bind_tc_ok] at run
        cases ok_inj run
        exact ⟨f.1.2.2.2.trans same.2.2.2, .inl (f.2.1.trans pr),
          fun r => .cosign S r (by simpa [long, Short] using short) len a⟩
  | abandon p =>
    refine follow_act fun hp x hx e x' _ run => ?_
    obtain ⟨y, a, k⟩ := WP.spec_imp_exists (calls p hp x hx).abandon
    simp only [a, bind_tc_ok] at run
    cases ok_inj run
    exact ⟨k.1.2.2.2, .inr k.2.1, fun r => .abandon r a⟩
  | discard p roles =>
    refine follow_act fun hp x hx e x' _ run => ?_
    obtain ⟨y, a, k⟩ := WP.spec_imp_exists ((calls p hp x hx).discard roles)
    simp only [a, bind_tc_ok] at run
    cases ok_inj run
    refine ⟨k.1.2.2.2, ?_, fun r => .discard r a⟩
    have w := k.2.1
    split at w
    exacts [.inr w, .inl w]
theorem steps_names [nunatak.Ext] (c m) (g : Code.State) : let g' := (steps c m g).2
    g'.names = g.names ∧ g'.link = g.link ∧ g'.kept = g.kept := by
  have a {α : Type} {p msg takes} {f : _ → Result (Except Abort α × _)} := act_fixed (c := c) (g := g) (p := p) msg takes f
  cases m <;> simp only [steps] <;> repeat' split
  all_goals first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨a.1, a.2.1, a.2.2.2.1⟩

/-! ## The move -/

variable {Y : Scene}
theorem Joint.more {n s B u} (J : Joint Y n s B u) : Joint Y (n + 1) s B u :=
  { J with count := ⟨J.count.1.trans (Nat.le_succ n), fun p => (J.count.2 p).trans (Nat.le_succ n)⟩ }
theorem Joint.signed {n s s' B u N' st'} (J : Joint Y n s B u) (f : Follow Y.calling s s')
    (e : s'.names = s.names ∧ s'.link = s.link ∧ s'.kept = s.kept) (w : Since B.notes N')
    (I : Code.Inv Y.C.O Y.c Y.K (Ground Y u.1.1 s.names s.link) s' N' st') :
    Joint Y (n + 1) s' { B with notes := N', stage := fun p => if (N'.party p).working.isSome then B.stage p else none }
      (withProto u st') := by
  refine { J.more with signing := e.1 ▸ e.2.1 ▸ I, placed := fun q hq => ?_, count := e.1 ▸ J.more.count, reached := fun q x' hx => ?_ }
  · have old := J.placed q hq
    have fq := f q
    split <;> rename_i hx <;> simp only [hx] at fq
    · obtain ⟨x, hx₀, seen, pr, -⟩ := fq
      simp only [show s.party q = some x from hx₀] at old
      have k : N'.kept = B.notes.kept := by rw [(I.holds q hq).kept, (J.signing.holds q hq).kept, e.2.2]
      have m := ((I.holds q hq).tracks hx).2.1.marks.2.2
      refine { old with stage := ?_, seen := seen ▸ old.seen, runs := k ▸ old.runs, kept := k ▸ old.kept, takes := fun y hy sp => ?_ }
      · have st := old.stage
        dsimp only
        rw [← m, working, Option.isSome_map]
        rcases pr with pr | pr <;> rw [pr]
        · cases h : x.preparing
          · trivial
          · rw [h] at st; exact st
        · trivial
      · obtain ⟨y₀, h₀, i, r, sp₀⟩ := w q y hy sp
        rw [← i, ← r]; exact old.takes y₀ h₀ sp₀
    · simp only [fq] at old
      simp only [old, ite_self]
  · have fq := f q
    simp only [show s'.party q = some x' from hx] at fq
    obtain ⟨x, hx₀, -, -, r⟩ := fq
    exact r (J.reached q x hx₀)
theorem matched_step_of (P : @Called Y.C.O Y.K Y.C.sign) (m : Step)
    (all : ∀ G, Firm G → @StepMatched Y.C.O Y.c Y.K G Y.C.sign m) : Matched Y (.step m) := by
  intro n s B u _ J
  show Sim _ _ (pure ((long m).elim _ _)) (Prog.serve Y.host ((long m).elim _ _) u)
  cases short : long m with
  | some r => exact .ret ⟨rfl, J.more⟩
  | none =>
    have calm := (calm_step Y.C.O.mac Y.c Y.K.a.1 m B.notes).split
    have S : Y.calling.Signs Y.C.sign := ⟨Y.C.returns.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have f := @follow_steps Y.C.sign _ _ _ _ _ P S _ _ _ J.signing m short
    have sim := sim_and (sim_left (all _ (firm_ground Y _ _ _) s _ _ J.signing)) (leaves_serve calm.2 (model Y.c Y.K) u.1.2.proto)
    simp only [Option.elim, bind_pure_comp]
    rw [Common.serve_map, serve_signing Y u calm.1, Functor.map_map]
    exact sim_map sim _ (fun a b r => by
      obtain ⟨⟨rfl, e, I⟩, w⟩ := r
      exact ⟨e, J.signed f (@steps_names Y.C.sign _ m s) w I⟩) fun b x => .inl x

end Refine.Nunatak.Whole
