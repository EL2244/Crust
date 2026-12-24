import Pingo.Robust.Statement.Late
import Pingo.Robust.Proof.Attempts.Close
import JointTest.Proof.Ends
import Common.Tools.Same
/-! # Exponents that are drawn at the turn -/
noncomputable section
namespace Pingo.Robust.Proof
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest JointTest.Test JointTest.Proof Units
open Finset hiding image
open scoped ENNReal
section General
variable {Q Q' Q'' α β σ σ' ε : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
/-- A host whose state has a hidden part, drawn from `D`, against a host that draws it late. -/
theorem spread {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {h' : (x : Q) → σ' → Prog Q' R' (R x × σ')} (D : PMF ε) (fill : σ → ε → σ')
    (Inv : σ → Prop) (step : ∀ x s, Inv s → ∃ (B : Type) (p : Prog Q' R' B) (f : B → R x × σ), h x s = f <$> p ∧ (∀ b, Inv (f b).2) ∧
      (sample D >>= fun E => h' x (fill s E)).Same (p >>= fun b => sample D >>= fun E => pure ((f b).1, fill (f b).2 E)))
    {k : α × σ → Prog Q' R' β} {k' : α × σ' → Prog Q' R' β} (hk : ∀ a s E, k' (a, fill s E) = k (a, s)) (p : Prog Q R α) (s : σ) (hs : Inv s) :
    (p.serve h s >>= k).Same (sample D >>= fun E => p.serve h' (fill s E) >>= k') := by
  induction p using Prog.induction_do generalizing s with
  | hp a => simp only [Common.serve_pure, pure_bind, hk]; exact (Prog.Same.sample_const _ _).symm
  | @hs _ l g ih =>
    simp only [Common.serve_seq, Common.serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact (Prog.Same.right _ fun b => ih b s hs).trans (Prog.Same.sample_swap _ _ _)
  | hc x g ih =>
    obtain ⟨B, p, f, e, inv, same⟩ := step x s hs
    have := same.left fun r => (g r.1).serve h' r.2 >>= k'
    simp only [Common.serve_seq, Common.serve_call, LawfulMonad.bind_assoc, pure_bind, e, bind_map_left] at this ⊢
    exact (Prog.Same.right _ fun b => ih _ _ (inv b)).trans this.symm
/-- Two hosts, one over the other, as one host. -/
def stackedHost (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → σ' → Prog Q'' R'' (R' x × σ')) (x : Q) (s : σ × σ') :
    Prog Q'' R'' (R x × σ × σ') := (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve g s.2
theorem serve_twice (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (g : (x : Q') → σ' → Prog Q'' R'' (R' x × σ')) (p : Prog Q R α) (s : σ) (t : σ') :
    (p.serve h s).serve g t = (fun r => ((r.1, r.2.1), r.2.2)) <$> p.serve (stackedHost h g) (s, t) := by
  induction p using Prog.induction_do generalizing s t with
  | hp a => rfl
  | @hs _ l f ih => simp only [Common.serve_seq, Common.serve_sample, bind_map_left, _root_.map_bind, ih]
  | hc x f ih => simp only [Common.serve_seq, Common.serve_call, stackedHost, bind_map_left, _root_.map_bind, ih]
theorem calls_served {c : Q → Bool} {c' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (u : ∀ x s, (h x s).Calls c' (c x).toNat) {p : Prog Q R α} {n : ℕ} (v : Law.Calls c p n) (s : σ) :
    Law.Calls c' (Prod.fst <$> p.serve h s) n := by
  have fin {γ δ : Type} {p : Prog Q' R' γ} {f : γ → Prog Q' R' δ} {a b : ℕ} (hp : p.Calls c' a) (hf : ∀ y, Law.Calls c' (f y) b) :
      Law.Calls c' (p >>= f) (a + b) := by
    induction p generalizing a with
    | ret y => exact Law.calls_mono (hf y) (Nat.le_add_left ..)
    | draw l g ih => exact fun y _ => ih y (hp y)
    | ask y g ih => exact ⟨hp.1.trans (Nat.le_add_right ..), fun r => Law.calls_mono (ih r (hp.2 r)) (by have := hp.1; omega)⟩
  induction p generalizing n s with
  | ret a => trivial
  | draw l f ih => exact fun b hb => ih b (v b hb) s
  | ask x f ih =>
    have := fin (u x s) fun y => ih y.1 (v.2 y.1) y.2
    rw [Nat.add_sub_cancel' v.1, ← _root_.map_bind] at this
    exact this
end General

variable {T : Test} {a : Turn T} (P : Naming a) (μ : PMF (T.Member → ZMod 512)) (N : Test.Counts) (κ : T.Known) (k : Key)
abbrev Exps (T : Test) := T.Member → ZMod 512
abbrev Waiting := (Slots T T.Slot × (ℕ → Option P.Named)) × List Bytes
def at' (E : Fin N.a → Exps T) (n : ℕ) : Exps T := if h : n < N.a then E ⟨n, h⟩ else 0
def teamed (w : Option P.Named) (e : Exps T) (z : T.Slot × Set T.Member) : T.Slot × Set T.Member :=
  ({ z.1 with team := w.elim z.1.team (P.team · e) }, z.2)
/-- The states of relay and game, when the waiting attempts have the exponents `E`. -/
def fill (s : Waiting P) (E : Fin N.a → Exps T) : (ℕ → Option (Option (Exps T))) × Slots T T.Slot × List Bytes :=
  (fun n => (s.1.1.1 n).map fun _ => (s.1.2 n).map fun _ => at' N E n, (fun n => (s.1.1.1 n).map (teamed P (s.1.2 n) (at' N E n)), s.1.1.2), s.2)
def Good (s : Waiting P) : Prop := ∀ n A, s.1.2 n = some A → n < N.a ∧ ∃ z e, s.1.1.1 n = some z ∧ z.1.team = P.team A e
variable {P N}
theorem fill_update (s : Waiting P) (E) (n : ℕ) (z w c l) : fill P N (((update s.1.1.1 n z, c), update s.1.2 n w), l) E =
    (update (fill P N s E).1 n (z.map fun _ => w.map fun _ => at' N E n),
      (update (fill P N s E).2.1.1 n (z.map (teamed P w (at' N E n))), c), l) := by
  refine Prod.ext (funext fun m => ?_) (Prod.ext (Prod.ext (funext fun m => ?_) rfl) rfl) <;> by_cases e : m = n <;> simp [fill, e]
theorem fill_idle (s : Waiting P) (E) {n : ℕ} (h : n < N.a) (w : s.1.2 n = none) (e) : fill P N s (update E ⟨n, h⟩ e) = fill P N s E := by
  have (m) (hm : m ≠ n) : at' N (update E ⟨n, h⟩ e) m = at' N E m := by
    unfold at'; split_ifs
    exacts [update_of_ne (fun c => hm (congrArg Fin.val c)) .., rfl]
  refine Prod.ext (funext fun m => ?_) (Prod.ext (Prod.ext (funext fun m => ?_) rfl) rfl) <;> by_cases e : m = n <;>
    simp [fill, e, w, this]
  rfl
theorem at_self (E : Fin N.a → Exps T) {n : ℕ} (h : n < N.a) (e) : at' N (update E ⟨n, h⟩ e) n = e := by rw [at', dif_pos h, update_self]
theorem resample {Q β : Type} {R : Q → Type} (i : Fin N.a) (f : (Fin N.a → Exps T) → Prog Q R β) :
    (sample (each N.a fun _ => μ) >>= f).Same (sample μ >>= fun e => sample (each N.a fun _ => μ) >>= fun E => f (update E i e)) :=
  fun _ g u => ext_mean fun φ => by
    simp only [mean_lawWith_sample_seq]; exact mean_each_update (fun _ => μ) i _
theorem good_update {s : Waiting P} (h : Good P N s) (n : ℕ) (z w c l)
    (new : ∀ A, w = some A → n < N.a ∧ ∃ y e, z = some y ∧ y.1.team = P.team A e) :
    Good P N (((update s.1.1.1 n z, c), update s.1.2 n w), l) := fun m A e => by
  by_cases c : m = n
  · subst c; simpa using new A (by simpa using e)
  · simpa [c] using h m A (by simpa [c] using e)

theorem host_eq (x) (s : Waiting P) : hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k (.inr x) s =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (P.step μ N κ k x s.1).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) s.2 := rfl
theorem late_step (x) (s : Waiting P) (hs : Good P N s) : ∃ (B : Type) (p : Common.P B) (f : B → _ × Waiting P),
    hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k x s = f <$> p ∧ (∀ b, Good P N (f b).2) ∧
    (sample (each N.a fun _ => μ) >>= fun E =>
      stackedHost (P.relay μ N) (hostAll (signer a κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) x (fill P N s E)).Same
      (p >>= fun b => sample (each N.a fun _ => μ) >>= fun E => pure ((f b).1, fill P N (f b).2 E)) := by
  have idle (x r) (e : hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k x s = pure (r, s)) (e' : ∀ E,
      stackedHost (P.relay μ N) (hostAll (signer a κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) x (fill P N s E) = pure (r, fill P N s E)) :
      ∃ (B : Type) (p : Common.P B) (f : B → _ × Waiting P), hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k x s = f <$> p ∧ (∀ b, Good P N (f b).2) ∧
      (sample (each N.a fun _ => μ) >>= fun E =>
        stackedHost (P.relay μ N) (hostAll (signer a κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) x (fill P N s E)).Same
        (p >>= fun b => sample (each N.a fun _ => μ) >>= fun E => pure ((f b).1, fill P N (f b).2 E)) :=
    ⟨Unit, pure (), fun _ => (r, s), e, fun _ => hs, .of_eq (by simp only [e', pure_bind])⟩
  have st (E n) : (fill P N s E).1 n = none ↔ s.1.1.1 n = none := Option.map_eq_none_iff
  have wt (E n) : ((fill P N s E).1 n).join = (s.1.2 n).map fun _ => at' N E n := by
    cases w : s.1.2 n with
    | none => cases z : s.1.1.1 n <;> simp [fill, w, z]
    | some A => obtain ⟨-, z, -, e, -⟩ := hs n A w; simp [fill, w, e]
  rcases x with y | u | ⟨n, A | _ | x⟩
  · refine ⟨_, call y, (·, s), rfl, fun _ => hs, .trans (.of_eq ?_) (Prog.Same.sample_comm _ (call y) fun E o => pure (o, fill P N s E))⟩
    rfl
  · exact idle _ k.pub rfl fun _ => rfl
  · by_cases c : n < N.a ∧ s.1.1.1 n = none
    swap
    · exact idle _ () (by rw [host_eq, Naming.step, if_neg c]; rfl) fun E => by
        rw [stackedHost, Naming.relay, if_neg (by rwa [st])]; rfl
    have w : s.1.2 n = none := by
      by_contra w
      obtain ⟨A', w⟩ := Option.ne_none_iff_exists'.1 w
      obtain ⟨-, z, -, e, -⟩ := hs n A' w
      cases c.2.symm.trans e
    refine ⟨Unit, pure (), fun _ => ((), ((update s.1.1.1 n (some ({ team := P.team A 0 }, ∅)), s.1.1.2), update s.1.2 n (some A)), s.2),
      by rw [host_eq, Naming.step, if_pos c]; rfl, fun _ => good_update hs _ _ _ _ _ fun _ e => ⟨c.1, _, 0, rfl, Option.some.inj e ▸ rfl⟩, ?_⟩
    rw [pure_bind]
    refine .trans ((Prog.Same.right _ fun E => .of_eq ?_).trans (Prog.Same.sample_swap _ _ _)) (resample μ ⟨n, c.1⟩ _).symm
    rw [stackedHost, Naming.relay, if_pos (by rwa [st])]
    simp only [Common.serve_seq, Common.serve_sample, Common.serve_map, Common.serve_call, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [fill_update, fill_idle s E c.1 w, at_self, hostAll]
    have : (fill P N s E).2.1.1 n = none := Option.map_eq_none_iff.2 c.2
    rw [show (signer a κ (T.seen κ) N (pure k)).step k (.inr (n, .inl (.start (P.team A e)))) (fill P N s E).2.1 = _ from route_none this, if_pos c.1]
    rfl
  · cases w : s.1.2 n with
    | none =>
      refine idle _ none (by rw [host_eq, Naming.step, w]; rfl) fun E => ?_
      rw [stackedHost, Naming.relay, wt, w, update_eq_self_iff.2]
      · rfl
      · cases z : s.1.1.1 n <;> simp [fill, w, z]
    | some A =>
      obtain ⟨l, z, -, hz, -⟩ := hs n A w
      let s' (e) : Waiting P := (((update s.1.1.1 n (some ({ z.1 with team := P.team A e }, z.2)), s.1.1.2), update s.1.2 n none), s.2)
      refine ⟨_, sample μ, fun e => (some e, s' e), by rw [host_eq, Naming.step, w, hz]; rfl,
        fun _ => good_update hs _ _ _ _ _ nofun, (resample μ ⟨n, l⟩ _).trans (.right _ fun e => .right _ fun E => .of_eq ?_)⟩
      rw [stackedHost, Naming.relay, wt, w, Option.map_some, at_self, ← fill_idle (s' e) E l (update_self ..) e, fill_update]
      have h1 : ((fill P N s (update E ⟨n, l⟩ e)).1 n).map (fun _ => (none : Option (Exps T))) = some none := by simp [fill, hz]
      have h2 : (fill P N s (update E ⟨n, l⟩ e)).2.1.1 n = some ({ z.1 with team := P.team A e }, z.2) := by
        simp [fill, hz, w, at_self, teamed]
      have h3 : update (fill P N s (update E ⟨n, l⟩ e)).2.1.1 n (some ({ z.1 with team := P.team A e }, z.2)) = _ := update_eq_self_iff.2 h2.symm
      rw [h1, Option.map_some, Option.map_some]
      erw [h3]; rfl
  by_cases c : Starts x ∨ Waits x ∧ s.1.2 n ≠ none
  · exact idle _ (refuse x) (by rw [host_eq, Naming.step, if_pos c]; rfl) fun E => by
      rw [stackedHost, Naming.relay, if_pos (by simpa only [wt, ne_eq, Option.map_eq_none_iff] using c)]; rfl
  have e1 : hostAll (P.signer μ N κ k) ⟨N.a, 64, 0⟩ k (.inr (.inr (n, .other x))) s = (fun r => (r.1.1, (r.1.2, s.1.2), r.2)) <$>
      (route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) n x s.1.1).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) s.2 := by
    rw [host_eq, Naming.step, if_neg c, Common.serve_map, Functor.map_map]
  have e2 (E) : stackedHost (P.relay μ N) (hostAll (signer a κ (T.seen κ) N (pure k)) ⟨N.a, 64, 0⟩ k) (.inr (.inr (n, .other x))) (fill P N s E) =
      (fun r => (r.1.1, (fill P N s E).1, r.1.2, r.2)) <$> (route a (F := id) N (·.toSeen) (fun A => { team := A }) refuse (act a κ k) n x
        (fill P N s E).2.1).serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) s.2 := by
    rw [stackedHost, Naming.relay, if_neg (by simpa only [wt, ne_eq, Option.map_eq_none_iff] using c), Common.serve_map, Common.serve_call, hostAll,
      Functor.map_map, Functor.map_map]
    rfl
  have ns : starts x = none := by
    rcases x with x | x
    · cases x <;> first | rfl | exact absurd (.inl trivial) c
    · rfl
  cases hz : s.1.1.1 n with
  | none =>
    have u {γ : Type} {t : ℕ → Option γ} (h : t n = none) : (if n < N.a then update t n none else t) = t := by rw [← h, update_eq_self, ite_self]
    refine idle _ (refuse x) ?_ fun E => ?_
    · rw [e1, route_none hz, ns, Option.map_none, u hz]; rfl
    · have : (fill P N s E).2.1.1 n = none := Option.map_eq_none_iff.2 hz
      rw [e2, route_none this, ns, Option.map_none, u this]; rfl
  | some z =>
    have hz' (E) : (fill P N s E).2.1.1 n = some (teamed P (s.1.2 n) (at' N E n) z) := congrArg (Option.map _) hz
    have same (e) : (Allows a (teamed P (s.1.2 n) e z).1.toSeen z.2 x ↔ Allows a z.1.toSeen z.2 x) ∧
        ∃ (B : Type) (p : Prog (Ask (T.Latent × Pair)) Ask.Ans B) (g : B → Reply T x × T.Slot), act a κ k x z.1 = g <$> p ∧
        (s.1.2 n ≠ none → ∀ b, (g b).2.team = z.1.team) ∧
        ∀ e, act a κ k x (teamed P (s.1.2 n) e z).1 = (fun b => ((g b).1, (teamed P (s.1.2 n) e ((g b).2, z.2)).1)) <$> p := by
      cases w : s.1.2 n with
      | none => exact ⟨Iff.rfl, _, act a κ k x z.1, id, (id_map _).symm, nofun, fun _ => (id_map _).symm⟩
      | some A =>
        obtain ⟨-, _, e₀, hy, ht⟩ := hs n A w
        obtain rfl := Option.some.inj (hz.symm.trans hy)
        have b (e) := P.blind A e e₀
        have nw : ¬ Waits x := fun h => c (.inr ⟨h, w ▸ Option.some_ne_none _⟩)
        rcases x with (_ | t | ⟨i, tw⟩ | _ | ⟨i, ch⟩ | _) | ⟨i, tw⟩
        · cases ns
        · refine ⟨Iff.rfl, _, sample (T.toss z.1.team), fun ω => (some ω, { z.1 with tossed := some (t, ω) }), rfl, fun _ _ => rfl, fun e => ?_⟩
          rw [ht, ← (b e).2.1]; rfl
        · refine ⟨by simp only [Allows, Seen.Allows, teamed, Option.elim, ht, (b e).1], _, sample (T.draw κ k z.1.team i tw),
            fun d => (some (image k.1.2 d.2), z.1.opened k.1.2 i tw d), rfl, fun _ _ => rfl, fun e => ?_⟩
          rw [ht, ← (b e).2.2]; rfl
        · exact absurd trivial nw
        · refine ⟨Iff.rfl, _, T.act κ k (.score i ch) z.1, fun r => (r.1, { r.2 with team := z.1.team }), ?_, fun _ _ => rfl, fun e => ?_⟩
          · show T.act κ k (.score i ch) z.1 = _
            unfold Test.act
            cases hd : z.1.drawn i with
            | none => simp only [hd]; rfl
            | some d =>
              simp only [hd, _root_.map_bind]
              refine congrArg _ (funext fun s => ?_)
              split_ifs
              · simp only [_root_.map_bind]; rfl
              · rfl
          · show T.act κ k (.score i ch) { z.1 with team := P.team A e } = _
            unfold Test.act
            have o (Q) : ({ z.1 with team := P.team A e } : T.Slot).toSeen.Others i Q ↔ z.1.toSeen.Others i Q := by
              simp only [Seen.Others, ht, (b e).1]
            cases hd : z.1.drawn i with
            | none => simp only [hd]; rfl
            | some d =>
              simp only [hd, _root_.map_bind, o, ht, P.mute A e e₀, (b e).1]
              refine congrArg _ (funext fun s => ?_)
              split_ifs
              · simp only [_root_.map_bind]; rfl
              · rfl
        · exact absurd trivial nw
        refine ⟨by simp only [Allows, teamed, Option.elim, ht, (b e).1], _, sample (T.draw κ k z.1.team i tw),
          fun d => (some d.2, z.1), rfl, fun _ _ => rfl, fun e => ?_⟩
        rw [ht, ← (b e).2.2]; rfl
    by_cases ok : Allows a z.1.toSeen z.2 x ∧ (isRelease x → s.1.1.2 < N.s)
    swap
    · refine idle _ (refuse x) (by rw [e1, route_some hz, if_neg ok]; rfl) fun E => ?_
      rw [e2, route_some (hz' E), if_neg fun h => ok ⟨(same _).1.1 h.1, h.2⟩]; rfl
    obtain ⟨-, B, p, g, g1, g2, g3⟩ := same 0
    refine ⟨_, p.serve (answerAll ⟨N.a, 64, 0⟩ k.pub.pk) s.2, fun b => ((g b.1).1,
      ((update s.1.1.1 n (some ((g b.1).2, mark z.2 x)), s.1.1.2 + (isRelease x).toNat), update s.1.2 n (s.1.2 n)), b.2), ?_,
      fun b => good_update hs _ _ _ _ _ fun A w => ?_, .trans (.right _ fun E => .of_eq ?_) (Prog.Same.sample_comm _ _ _)⟩
    · rw [e1, route_some hz, if_pos ok, g1, update_eq_self]
      simp only [Common.serve_map, Functor.map_map]
    · obtain ⟨l, _, e₀, hy, ht⟩ := hs n A w
      obtain rfl := Option.some.inj (hz.symm.trans hy)
      exact ⟨l, _, e₀, rfl, (g2 (w ▸ Option.some_ne_none _) _).trans ht⟩
    · rw [e2, route_some (hz' E), if_pos ⟨(same _).1.2 ok.1, ok.2⟩, g3]
      have : update (fill P N s E).1 n (some ((s.1.2 n).map fun _ => at' N E n)) = (fill P N s E).1 :=
        update_eq_self_iff.2 (by simp [fill, hz])
      simp only [Common.serve_map, Functor.map_map, fill_update, Option.map_some, this, bind_pure_comp]
      rfl

theorem late : Late := by
  intro T a P μ N A
  refine ⟨fun deal => pr_same (.right _ fun u => .right _ fun d => ?_), fun q m h o => ⟨calls_served (fun x s => ?_) (h o).1 _,
    calls_served (fun x s => ?_) (h o).2 _⟩⟩
  · let fin (x : Bytes × Sig) (l : List Bytes) : Common.P Prop := do pure ((← accepts call 55 (Key.pub (u, d.2)).pk x.1 x.2) ∧ x.1 ∉ l)
    have := spread _ _ _ (late_step (P := P) (N := N) μ d.1 (u, d.2)) (k := fun r => fin r.1 r.2.2) (k' := fun r => fin r.1 r.2.2.2)
      (fun _ _ _ => rfl) (A (T.seen d.1)) (((fun _ => none, 0), fun _ => none), []) nofun
    have e (E) : fill P N (((fun _ => none, 0), fun _ => none), []) E = (fun _ => none, (fun _ => none, 0), []) := rfl
    simp only [e] at this
    refine this.trans ((Prog.Same.sample_const _ _).trans (.of_eq ?_))
    show _ = Prog.serve (hostAll (signer a d.1 (T.seen d.1) N (pure (u, d.2))) ⟨N.a, 64, 0⟩ (u, d.2)) (P.early μ N A (T.seen d.1))
      ((fun _ => none, 0), []) >>= fun r => fin r.1 r.2.2
    simp only [Naming.early, Common.serve_map, serve_twice, bind_map_left]
  all_goals
    rcases x with y | u | ⟨n, A | _ | x⟩
    · exact (Prog.Calls.call _).map
    · exact (Prog.Calls.call _).map
    · exact Prog.Calls.ite (fun _ => (Prog.Calls.call _).map) trivial
    · trivial
    · exact Prog.Calls.ite trivial (Prog.Calls.call _).map

end Pingo.Robust.Proof
