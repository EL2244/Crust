import MoulinUnaided.Carries.Proof.Active.ResharedWhole
import MoulinUnaided.Carries.Proof.Active.Ties
import MoulinUnaided.Proof.Active.Reshared
/-! # The path of the resharing under keys that each party makes -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined MoulinUnaided.Played
open OneKey (Tools keyFor)
open OneKey.Reshared (reachesC quad_ok com_zero com_one)
open EngineWire.Played (nonces PlaysC)
open MoulinUnaided.Witness (table mem_unif)
open Played (unvia only no_extra read_walk bare)
open Crossed (met onKeys sideKey)

attribute [local irreducible] Engine.crs EngineWire.matrix Common.each relayC in
theorem passesC (hF : EngineWire.ForgetsC) (hR : Readers) (hP : PlaysC) : PassesC := by
  intro T old sid K₀ X κ σ _ _ _ party F₀ Ψ a N ⟨inj, home⟩ hf
  obtain ⟨w, hw, right⟩ := Crossed.right_all (κ := κ) a (by push_cast; linarith)
  let s₀ : (plan T).S := (T.name old, 0, 1); let s₁ : (plan T).S := (T.name sid, 0, 4); let s₂ : (plan T).S := (T.name sid, 1, 4)
  let U₁ := met w (fun _ => none) s₀ (a 0) (a 1); let U₂ := met w U₁ s₁ (a 2) (a 3); let U := met w U₂ s₂ (a 4) (a 5)
  let Good (s : (plan T).S) := ∃ k, ∀ d, ∃ p, U (s, d) = some p ∧ sideKey F₀ w (s, d) p = k
  let K (s : (plan T).S) : Octets 32 := if h : Good s then h.choose else 0
  have apart {x y : EngineWire.Name G₅} {p q : Fin 5 × Fin 5} (h : p ≠ q) : ((x, p) : (plan T).S) ≠ (y, q) := fun e => h (congrArg Prod.snd e)
  have n₀₁ : s₀ ≠ s₁ := apart (by decide)
  have n₀₂ : s₀ ≠ s₂ := apart (by decide)
  have n₁₂ : s₁ ≠ s₂ := apart (by decide)
  have g₀ : Good s₀ := by
    simp only [Good, U, U₂, Crossed.met_ne n₀₂, Crossed.met_ne n₀₁]
    exact Crossed.met_key (right 0) (right 1)
  have g₁ : Good s₁ := by
    simp only [Good, U, Crossed.met_ne n₁₂]
    exact Crossed.met_key (right 2) (right 3)
  have g₂ : Good s₂ := Crossed.met_key (right 4) (right 5)
  let G (k : OneKey.PairKey T) (x : OneKey.Early G₅ ⊕ OneKey.Late) : OneKey.Stream := ((MadeKeys.plan T).root k).elim default fun r =>
    (Ψ.prf (if r.2 then (Ψ.prf (K r.1) (.inr ((plan T).label r.1))).2 else K r.1) (.inl x)).1
  let ok (k : OneKey.PairKey T) := ∃ r ∈ (MadeKeys.plan T).root k, Good r.1
  let h := onKeys (Z := X) party F₀ Ψ.prf (flat T) table w
  have use (b x) (q : ok (pairKey T x)) : h (.inr (b, x)) U (G (pairKey T x) (flat T x)) U := by
    obtain ⟨r, root, q⟩ := q
    obtain ⟨p, e, e'⟩ := q.choose_spec b
    refine ⟨rfl, r, p, root, e, ?_⟩
    rw [e', ← show K r.1 = _ from dif_pos q]
    exact congrArg (Option.elim · _ _) root
  have path := reachesC (σ := ⟨table, fun y => (G (.inl y.1) (.inl y.2)).1, fun k => ok (.inl k),
    fun y => (G (keyFor T y.1) (.inr (T.suite.hashed y.2))).2, fun k => ok (keyFor T k)⟩) hP N ⟨_, rfl, g₀⟩ ⟨_, rfl, g₀⟩ ⟨_, rfl, g₁⟩ ⟨_, rfl, g₂⟩
    fun k _ e q => show ok (keyFor T k) from e ▸ q
  let g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32)
    | .inl .keys => fun _ => κ.keygen.support_nonempty.some.1 | .inl (.send t) => (w.2 t).1 | .inl (.half ..) => 0 | .inr _ => ()
  have eq := read_forgetC (C := {2}) (win := loggedC fun r _ => pure r) (win' := OneKey.loggedC fun r _ => pure r) hF hR (fun _ _ => rfl) g
    fun _ => relayC T old sid
  replace path := only (only (unvia (Eq.mpr (congrArg (fun D => Walk _ D () True ()) eq) path))
    ((hR τ _ _ _ _ _ rounds _ T.suite (boardC caps T limits 5) {2} _).2 _)) no_extra
  refine Crossed.chance_walk (o := table) (fun z => by cases z <;> exact mem_unif _) hw (T' := U) (Walk.via ?_)
  refine Eq.mpr (congrArg (fun A => Walk _ (readGame (τ := τ) (boardC caps T limits 5) {2} _ A) _ True U) (funext fun i => ?_))
    (read_walk (τ := τ) (A := fun _ => (relayC T old sid).via upC) (q := exchanges old sid a) (b := ()) (s₁ := U) ?_ ?_ ?_)
  · rw [upwardC, movingC, via_bind, via_via]
    refine congrArg₂ _ rfl (funext fun _ => ?_)
    rw [via_via, via_via]
    exact congrArg (relayC T old sid).via (funext fun x => via_call ..)
  · refine Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ _ => trivial) fun _ => trivial
    exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun x => by cases x <;> first | trivial | exact fun _ => trivial) (.none _ 0)
  · have one {V : Crossed.Holds (plan T) κ σ} {s : (plan T).S} {i j : Fin 6} (ha : party (σ.host (a i)) = s.2.2) (hb : party (σ.host (a j)) = s.2.1)
        (ne : s.2.2 ≠ s.2.1) (no : ∀ d, V (s, d) = none) (new : ∀ t, ∀ p ∈ V t, ∃ k, p.slot = a k ∧ k ≠ i ∧ k ≠ j) :
        Walk (fun y V r V' => h (.inl (.inr y)) V r V') (exchange s (a i) (a j)) V () (met w V s (a i) (a j)) := by
      obtain ⟨f, f'⟩ := Crossed.met_free (π := plan T) (w := w) ha hb (fun e => ne (by rw [← ha, ← hb, e])) no fun t p e =>
        let ⟨_, q, n, n'⟩ := new t p e; ⟨fun c => n (inj (q ▸ c)), fun c => n' (inj (q ▸ c))⟩
      exact .ask _ V ⟨rfl, rfl⟩ (.ask _ V ⟨rfl, rfl⟩ (.ask () _ ⟨f, rfl⟩ (.ask () _ ⟨f', rfl⟩ (.ret _ _))))
    have u₁ (t p) (e : U₁ t = some p) : p.slot = a 0 ∨ p.slot = a 1 := (Crossed.met_get e).elim (·.2) nofun
    refine Walk.via (Walk.mono (fun y V r V' m => Walk.call (Walk.call (h := h) (x := .inl (.inr y)) m)) ((one (s := s₀) (home 0) (home 1) (show (1 : Fin 5) ≠ 0 by decide) (fun _ => rfl) fun _ _ e => by cases e).bind
      ((one (s := s₁) (home 2) (home 3) (show (4 : Fin 5) ≠ 0 by decide) (fun d => Crossed.met_ne n₀₁.symm d) fun t p e => ?_).bind
        (one (s := s₂) (home 4) (home 5) (show (4 : Fin 5) ≠ 1 by decide) (fun d => (Crossed.met_ne n₁₂.symm d).trans
          (Crossed.met_ne n₀₂.symm d)) fun t p e => ?_))))
    · rcases u₁ t p e with q | q <;> exact ⟨_, q, by decide, by decide⟩
    · rcases Crossed.met_get e with ⟨-, q | q⟩ | e
      exacts [⟨_, q, by decide, by decide⟩, ⟨_, q, by decide, by decide⟩, by rcases u₁ t p e with q | q <;> exact ⟨_, q, by decide, by decide⟩]
  suffices ∃ u, Walk _ _ U True u ∧ u = U by obtain ⟨_, m, rfl⟩ := this; exact m
  refine path.sim (I := fun _ u => u = U) ?_ U rfl
  rintro (((z | (_ | _) | y) | y) | ⟨i, k, x⟩) _ r _ _ rfl ⟨extra, fits, m⟩ <;> refine ⟨U, ?_, rfl⟩
  · cases m with | ask y _ hy m => cases m; exact .ask _ U ⟨hy, rfl⟩ (.ret _ _)
  · exact .ret _ _
  · cases m; exact .ret _ _
  · cases m with | ask y' _ hy m =>
      cases m; obtain ⟨q, rfl⟩ := hy
      exact .ask _ U (use _ (.inl y.2) q) (.ret _ _)
  · cases extra
  · obtain rfl : k = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false fits)).1
    cases m with | ask y' _ hy m =>
      cases m; obtain ⟨q, rfl⟩ := hy
      exact .ask _ U (use _ (.inr x) q) (.ret _ _)
end MoulinUnaided.Active.Reshared
