import MoulinUnaided.Proof.Active.CutGuard
import MoulinUnaided.Proof.Played.EngineRelayed
import MoulinUnaided.Proof.Played.Whole
/-! # With no cut, the watcher sees the session pass -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function MoulinUnaided.Played
open EngineWire.Witness (takes)
open EngineWire.Played (session nonces top seated ends_laid walk_of_path)
open MoulinUnaided.Engine.Witness MoulinUnaided.Engine.Witness.Small
variable {G : Setup} {α β γ : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) {i : Party G} {s : Name G}

section
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem walk_leaves {h : Host R σ} {p : Prog Q R β} {t a t'} (w : Walk h p t a t') {P : β → Prop} (l : Leaves P p) : P a := by
  induction w with
  | ret => exact l
  | draw b _ _ ih => exact ih (l b)
  | ask r _ _ _ ih => exact ih (l r)
theorem walk_unvia {h : Host R' σ} {g : (x : Q) → Prog Q' R' (R x)} {p : Prog Q R β} {t a t'} (w : Walk h (p.via g) t a t') :
    Walk (fun x s y s' => Walk h (g x) s y s') p t a t' := by
  induction p generalizing t with
  | ret b => cases w; exact .ret _ _
  | draw μ k ih => cases w with | draw c hc r => exact .draw c hc (ih c r)
  | ask x k ih => obtain ⟨y, s₁, r₁, r₂⟩ := Walk.split (p := g x) w; exact .ask y s₁ r₁ (ih _ r₂)
theorem leaves_ite {P : β → Prop} {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : Leaves P p) (h' : Leaves P p') :
    Leaves P (if c then p else p') := by split <;> assumption
theorem leaves_good {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {bad : Q → Bool} {I : σ → Prop}
    (stay : ∀ x t, bad x = false → I t → Leaves (I ·.2) (h x t)) {p : Prog Q R β} (c : p.Calls bad 0) {t} (m : I t) : Leaves (I ·.2) (p.serve h t) := by
  induction p generalizing t with
  | ret => exact m
  | draw d k ih => exact fun b => ih b (c b) m
  | ask x k ih =>
    have e : bad x = false := by have := c.1; cases e : bad x <;> simp_all
    exact (stay x t e m).bind fun r m => ih r.1 (by simpa [e] using c.2 r.1) m
end
theorem all {Q : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := Leaves.of_forall (fun _ => trivial) p
variable (ρ : Rules G) (L : Limits) (S : Crs G)
theorem wire_nonces (W₀) (x : Move F Γ) (w : Desk G) (v : Noted G) (e : v.nonces = w.nonces) :
    Leaves (fun r => (v.note i s (.inl x) r.1).nonces = r.2.nonces) (wire L W₀ x w) := by
  cases x with
  | base x => exact fun _ => e
  | G x => exact fun _ => e
  | key => exact fun _ => e
  | start j t =>
    refine (all (op .look)).bind fun l _ => ?_
    generalize w.matrices L W₀ t = y
    cases y with
    | none => exact e
    | some W =>
      dsimp only; split_ifs
      exacts [(all _).bind fun m _ => by cases m <;> exact e, e]
  | begin k ns =>
    refine (all (op .look)).bind fun l _ => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, _⟩
    · exact e
    · dsimp only; split_ifs
      exacts [(all _).bind fun _ _ => congrArg (update · _ _) e, e]
  | reply k r held sum tags =>
    refine (all (op .look)).bind fun l _ => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, a⟩
    · exact e
    generalize w.nonces k = y
    rcases y with _ | ns
    · exact e
    refine leaves_ite ((all _).bind fun y _ => ?_) e
    rcases y with _ | ⟨u, y⟩
    · exact e
    have e' : v.nonces = (if a = some .two ∧ (honest d.1.old).head? = some i then d.1.to.elim w fun ρ =>
        { w with seeded := update w.seeded (ρ, earlier (l.take k) + 1) (some u.2) } else w).nonces := by
      split_ifs; swap; · exact e
      cases d.1.to <;> exact e
    refine (all _).bind fun m _ => ?_
    cases m with
    | none => exact e'
    | some m => exact (all _).bind fun _ _ => e'
  | pass k u tags =>
    refine (all (op .look)).bind fun l _ => ?_
    generalize l[k]? = y
    rcases y with _ | ⟨i, d, _⟩
    · exact e
    exact leaves_ite ((all _).bind fun _ _ => leaves_ite (fun r => by cases r <;> exact e) e) e
/-- The watcher notes the runs and the nonces that the network keeps. -/
def Same (v : Noted G) (w : Whole Γ) : Prop := v.runs = w.1.runs ∧ v.nonces = w.2.1.nonces
theorem named_same (x : Move F Γ ⊕ Small Γ) {v : Noted G} {w : Whole Γ} (e : Same v w) :
    Leaves (fun r => Same (v.note i s x r.1) r.2) (Named.lines Φ ρ L S x w) := by
  have one (y : Move F Γ) (z : Desk G × Held Γ) (e : v.nonces = z.1.nonces) :
      Leaves (fun r => (v.note i s (.inl y) r.1).nonces = r.2.1.nonces) (Named.carried ρ L S (.inl (.inl y)) z) :=
    Leaves.map _ (WireKeys.leaves_serve (WireKeys.leaves_via (wire_nonces L _ y z.1 v e) _) _ _)
  have ask (y : Move F Γ) (k : y.Reply → Book Γ) (z : Desk G × Held Γ) (e : v.nonces = z.1.nonces)
      (h : ∀ r, (v.note i s (.inl y) r).runs = (k r).runs) : Leaves (fun r => Same (v.note i s (.inl y) r.1.1) (r.1.2, r.2))
      (((fun r => (r, k r)) <$> Named.pass y).serve (Named.carried ρ L S) z) := (one y z e).bind fun r m => ⟨h _, m⟩
  refine Leaves.map _ ?_
  rcases x with (x | ⟨k, t⟩ | ⟨c, ns⟩ | ⟨c, r, held, sum, tags⟩ | ⟨c, u, tags⟩ | x | ⟨n, a, b, k⟩) | y
  · exact ask (.base x) (fun _ => w.1) _ e.2 fun _ => e.1
  · exact ask (.start k t) (fun r => if r then { w.1 with runs := w.1.runs ++ [(k, t)] } else w.1) _ e.2 fun r => by
      cases r; exacts [e.1, congrArg (· ++ _) e.1]
  · exact ask (.begin c ns) (fun r => r.elim w.1 fun m => { w.1 with ready := (c, ns, m.listed) :: w.1.ready }) _ e.2 fun r => by cases r <;> exact e.1
  · simp only [Named.padding]
    split
    swap; · exact ask (.reply c r held sum tags) (fun _ => w.1) _ e.2 fun r => by cases r <;> exact e.1
    split_ifs
    swap; · exact ask (.reply c r held sum tags) (fun _ => w.1) _ e.2 fun r => by cases r <;> exact e.1
    rw [serve_seq]
    refine Leaves.bind (leaves_good (I := fun z : Desk G × Held Γ => v.nonces = z.1.nonces) (bad := Sum.isLeft) ?_
      (Prog.Calls.map (calls_mem fun j _ => Prog.Calls.map (by split_ifs; exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]))) e.2) fun z m =>
      ask (.reply c r (cells z.1) sum tags) (fun _ => { w.1 with ready := w.1.ready.filter (·.1 ≠ c) }) _ m fun r => by cases r <;> exact e.1
    rintro (_ | _) _ b m
    · cases b
    · exact fun _ => m
  · exact ask (.pass c u tags) (fun _ => w.1) _ e.2 fun r => by cases r <;> exact e.1
  · exact ask (.G x) (fun _ => w.1) _ e.2 fun _ => e.1
  · exact ask (.key n a b k) (fun _ => w.1) _ e.2 fun _ => e.1
  · exact fun _ => e
theorem lines_same (x : Move F Γ ⊕ Small Γ) {v : Noted G} {w : Whole Γ} (e : Same v w) :
    Leaves (fun r => Same (v.note i s x r.1) r.2) (lines Φ ρ L S x w) := lines_forget Φ ρ L S x w ▸ WireKeys.leaves_via (named_same Φ ρ L S x e) _
theorem walk_watch {σ : Type} {h : Host _ σ} {p : Moves F Γ β} {v : Noted G} {w w' : Whole Γ} {t t' a} (e : Same v w)
    (m : Walk h (p.serve (lines Φ ρ L S) w) t (a, w') t') :
    ∃ v', Same v' w' ∧ Walk h ((p.serve (watch i s) v).serve (lines Φ ρ L S) w) t ((a, v'), w') t' := by
  induction p generalizing v w t with
  | ret b => cases m; exact ⟨v, e, .ret _ _⟩
  | draw μ k ih => cases m with | draw c hc r => exact (ih c e r).imp fun _ q => ⟨q.1, .draw c hc q.2⟩
  | ask x k ih =>
    obtain ⟨y, t₁, r₁, r₂⟩ := Walk.split (p := lines Φ ρ L S x w) m
    exact (ih y.1 (walk_leaves r₁ (lines_same Φ ρ L S x e)) r₂).imp fun _ q => ⟨q.1, r₁.bind q.2⟩
theorem session_went (t : Task G) (o n u) (hi : (honest t.old).head? = some i) (v : Noted G) :
    Leaves (fun r => r.1.1.isSome → r.2.Is i s o → r.2.went) ((session (F := F) Φ t o S ρ n u).serve (watch i s) v) := by
  simp only [session, serve_seq, hi, Option.elim_some]
  refine (all _).bind fun _ _ => (all _).bind fun _ _ => (all _).bind fun _ _ => (all _).bind fun _ _ => ?_
  rintro (_ | r)
  exacts [nofun, fun _ m => .inr m]
/-- A path of the relay, under the watcher. -/
theorem walk_went {g ok y w' log a} {t : Task G} {n u} (hi : (honest t.old).head? = some i)
    (seat : w'.1.runs[0]? = some (i, t) ∧ w'.2.1.nonces 0 = some (nonces t 0)) (some : a.1.isSome)
    (m : Walk (top (F := F) g ok y) ((session Φ t 0 S ρ n u).serve (lines Φ ρ L S) .init) [] (a, w') log) : ∃ v : Noted G, v.went ∧
    Walk (top g ok y) (((session Φ t 0 S ρ n u).serve (watch i (t, nonces t 0)) .init).serve (lines Φ ρ L S) .init) [] ((a, v), w') log := by
  obtain ⟨v, e, m⟩ := walk_watch (i := i) (s := (t, nonces t 0)) (v := .init) Φ ρ L S ⟨rfl, rfl⟩ m
  exact ⟨v, walk_leaves m (WireKeys.leaves_serve (session_went Φ ρ S t 0 n u hi _) _ _) some ⟨e.1 ▸ seat.1, e.2 ▸ seat.2⟩, m⟩
attribute [local irreducible] crs matrix Common.each session in
theorem passes : Passes := fun Z C R n ρ Γ Φ L ok hR hn ht e hL i hi => by
  obtain ⟨Idle, i₀, go⟩ := seated _ (takes _).face Γ Φ (Joined.rules n) L (lone fun _ => uncell fun _ => -1)
  let y₀ : Wide.Ans Γ := ((default, 0), 0)
  obtain ⟨a, out, e, w', d, _, seat, -, -, -, -, -, -, -, p⟩ := go (fun _ => y₀) (fun _ => True) _ _ _ _ 14 _ (Joined.setup_ok ok) ht i₀ id
    (fun _ => ⟨hR, hL⟩) ((Nat.zero_add _).trans_le (((card_le_univ _).trans_eq (Fintype.card_fin _)).trans hn)) (if_pos e.symm)
    (Joined.rules_ok n _ ht) (Joined.Witness.programs ht).1 (fun _ _ _ _ _ => trivial) (ends_laid n ok ht)
  obtain ⟨v, went, p⟩ := walk_went Φ _ L _ hi (seat i hi) rfl (p (fun _ => ()) () [])
  have hs := lone_mem (G := Z.setup C R) fun _ => uncell fun _ => -1
  have hW : (lone (G := Z.setup C R) fun _ => uncell fun _ => -1).W = 0 := rfl
  generalize lone (G := Z.setup C R) _ = s at p hs hW
  let K := (takes (Z.setup C R)).after Joined.layout
  let T := Read (Z.setup C R) → Option (Wide.Ans Γ)
  let h : Host (Two K.V (Two (fun _ : Cut (Z.setup C R) => Unit) fun _ : Read (Z.setup C R) => Wide.Ans Γ)) Unit
    | .inl _, _, _, _ => False | .inr (.inl p), _, _, _ => p = ⊥ | .inr (.inr _), _, r, _ => r = y₀
  obtain ⟨u, m, -⟩ := p.unserve.sim (h' := MoulinUnaided.Played.atop h fun x t => Named.host Φ (Joined.rules n) L s K (.inl x) t) (I := fun w u => u.1.1 = w.1)
    (fun x w r w₁ u c m => by
      rw [MoulinUnaided.Played.atop, ← lines_forget] at m
      obtain ⟨k, m, -⟩ := Walk.sim (h' := MoulinUnaided.Played.atop h (Named.atop K)) (I := fun _ _ => True) (fun x _ r _ k _ m => by
        rcases x with (x | ⟨ex, l⟩ | ⟨v, e⟩) | y <;> cases m with | ask _ _ m q => cases q; first
          | exact m.elim
          | exact ⟨k, .draw _ m.1 (.ret _ _), trivial⟩
          | exact ⟨k, .ask _ () m.2.1 (.ret _ _), trivial⟩
          | obtain ⟨⟨⟨⟩, c⟩, _⟩ := k
            have e' (o) : (takes _).handOver v o ((), c) = pure (some (), (), c) := if_pos trivial
            refine ⟨(((), c), ()), ?_, trivial⟩
            show Walk h (Prog.via _ ((takes _).handOver v e ((), c))) _ _ _
            rw [e', m.1]; exact .ret _ _) (walk_unvia m) (u.1.2, ()) trivial
      exact ⟨((w₁.1, k.1), ()), by rw [MoulinUnaided.Played.atop, Named.host, c]; exact m.serve.map _, rfl⟩) ((.init, (), []), ()) rfl
  have g : Walk h (Named.game Φ (Joined.rules n) L K (cutting i (⟨.make ρ⟩, nonces ⟨.make ρ⟩ 0) ⊥ fun x =>
      session Φ ⟨.make ρ⟩ 0 x.2 (Joined.rules n) 21 fun _ => ())) () True () := by
    refine Walk.bind (a := s) (s' := ()) (Walk.bind (a := s) (s' := ()) ?_ (Walk.bind (.sample EngineWire.Witness.matrices_zero ()) ?_))
      (Walk.bind (a := ((), (), [])) (.ret _ ()) (Walk.bind (a := (true, u.1)) (s' := ()) (.ask () () rfl ?_) ?_))
    · exact OneKey.Played.walk_draws _ s (by rwa [lawM_string])
    · rw [show (fun j => nth (0 : Matrices) ((Z.setup C R).point j - 1)) = s.W by rw [hW]; funext j; unfold nth; split_ifs <;> rfl]; exact .ret _ _
    · show Walk _ (Prog.serve _ (Prog.via _ _) _) _ _ _
      rw [via_map, Common.serve_map, Common.serve_via, ← decide_eq_true went]
      exact Walk.map (a := ((_, v), u.1)) _ (by
        convert m.serve using 3
        all_goals first | exact funext fun _ => serve_call .. | rfl)
    · exact (congrArg (fun a => Walk h (.ret (true = true)) () a ()) (eq_self true)).mp (.ret _ _)
  obtain ⟨z, g, late, -⟩ := g.sim (h' := MoulinUnaided.Played.atop (still fun z : Empty => z.elim) fun y (u : Sides (Z.setup C R) × T) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (marking (Γ := Γ) y u.1).serve (keeps fun _ => unif (Wide.Ans Γ)) u.2)
    (I := fun _ u => ¬ u.1.1.late ∧ ∀ x r, u.1.2 x = some r → r = y₀) (fun y _ r _ u c m => by
      rcases y with z | p | ⟨j, x⟩
      · exact m.elim
      · cases m; exact ⟨((_, u.1.2), ()), .ret _ _, fun q => q.elim c.1 fun ⟨_, _, q, _⟩ => q, c.2⟩
      · cases m
        rcases q : u.1.2 (j.filter (u.1.1.cut · x.handle), x) with _ | r
        · refine ⟨(({ u.1.1 with read := fun k h => u.1.1.read k h ∨ j = some k ∧ h = x.handle },
            @update _ _ (fun a b => propDecidable (a = b)) u.1.2 (j.filter (u.1.1.cut · x.handle), x) (some y₀)), ()), ?_, c.1, fun x' r e => ?_⟩
          · simp only [MoulinUnaided.Played.atop, marking, Prog.serve, keeps, q]
            exact .draw y₀ (PMF.mem_support_uniformOfFintype _) (.ret _ _)
          · by_cases b : x' = (j.filter (u.1.1.cut · x.handle), x)
            exacts [by subst b; simpa using e.symm, c.2 _ _ (by simpa [b] using e)]
        · refine ⟨(({ u.1.1 with read := fun k h => u.1.1.read k h ∨ j = some k ∧ h = x.handle }, u.1.2), ()), ?_, c.1, c.2⟩
          simp only [MoulinUnaided.Played.atop, marking, Prog.serve, keeps, q, c.2 _ _ q]
          exact .ret _ _) ((.init, fun _ => none), ()) ⟨id, nofun⟩
  refine Walk.pos (g := fun z => z.elim) (fun z => z.elim) ?_
  rw [game, aside, Common.serve_map, serve_serve_pair, Functor.map_map, Functor.map_map]
  exact (eq_true (And.intro trivial late)) ▸ g.serve.map _
end MoulinUnaided.EngineWire.Apart.Witness
