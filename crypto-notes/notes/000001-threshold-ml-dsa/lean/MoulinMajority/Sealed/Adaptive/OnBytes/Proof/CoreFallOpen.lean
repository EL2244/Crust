import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreSealing
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreStopRun
/-! # A fall: the strings that open -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
variable [Bad] {E : Dig → Party G → Prop}
namespace Both
omit [Bad] in
theorem run_lifts (f : α → Calls G β) (l : List α) (b : Books D) : (l.mapM fun a => (liftM (f a) : Deed D β)).run b = (·, b) <$> l.mapM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    show (f a >>= fun x => pure (x, b)) >>= _ = _
    rw [LawfulMonad.bind_assoc, _root_.map_bind]
    refine congrArg (f a >>= ·) (funext fun x => ?_)
    rw [pure_bind, _root_.map_bind]
    show (l.mapM fun a => (liftM (f a) : Deed D β)).run b >>= _ = _
    rw [ih, bind_map_left]; rfl
/-- The disclosure reads the failed sessions of the books alone. -/
theorem shownBy_same {g : Fix G} {k : Party G} {a : Proc G} {b b' : Books D} {σ s σ'} (r : acts g (shownBy k a) b σ = .pure ((s, b), σ'))
    (e : b'.failed = b.failed) : acts g (shownBy k a) b' σ = .pure ((s, b'), σ') := by
  have one (b : Books D) : (shownBy k a : Deed D _).run b = (·, b) <$> (do
      let seeds ← (places a.t k).mapM fun c => (if (b.failed.lookup (a.rid, k)).isSome then aid (.showSeed (a.sown k) c) else pure 0 : Calls G _)
      pure (disclosure seeds (← (partners a.t k).mapM fun j => b.runKey k j a.rid))) := by
    show StateT.run (m := Calls G) (List.mapM _ (places a.t k)) b >>= _ = _
    rw [run_lifts, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun x => ?_)
    show StateT.run (m := Calls G) (List.mapM _ (partners a.t k)) b >>= _ = _
    rw [run_lifts, bind_map_left, _root_.map_bind]; rfl
  have : (shownBy k a : Deed D _).run b' = (fun y => (y.1, b')) <$> (shownBy k a : Deed D _).run b := by
    rw [one, one, Functor.map_map]; simp only [Books.runKey, e]
  rw [acts, this]; exact rights_map _ r
/-- The shelf shows more names. -/
theorem Wide.shelf {N} (h : w.Wide m N E) {u : Shelf G} (e : u.sown = w.u.sown) (gr : Grown w.g w.u u) : Wide { w with u := u } m N E := by
  have st := h.static.stock.grown gr
  obtain ⟨_, _, _, _, _, _, _⟩ := u
  obtain ⟨-, l, -, -⟩ := gr
  dsimp only at e l; subst e l
  exact { h with static := { h.static with stock := st }, tags := { h.tags with }, phases := { h.phases with }, seals := fun pads hp => { h.seals pads hp with } }
/-- One record opens. -/
theorem Wide.one (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m (fun _ _ => False) E) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f)
    (o : w.B.Whole l v (among f l)) (pend : l = .view → E v k) (hd : (w.s.held.lookup (l, v, k)).isSome) :
    ∃ said made base z u y s, (∀ d L pads, acts w.g (match l with | .view => plain k f | .failed => shownBy k f.1) { shell w.B d L with pads := pads } (w.z, w.u) =
      .pure ((s, { shell w.B d L with pads := pads, said := said, made := made, base := base }), z, u)) ∧
    (w.fed' said made base z u).Wide m (fun _ _ => False) (fun v' k' => E v' k' ∧ (Label.view, v', k') ≠ (l, v, k)) ∧ y = sum w.g w.K l v (among f l) k ∧
    w.s.held.lookup (l, v, k) = some (y, shifted (w.g (.inl (.cover l v k))) (List.replicate 48 0 ++ s)) := by
  cases l with
  | view =>
    obtain ⟨t, x, r, H, a, -, -, sn, -, -, ft, -, -, fp, sh, hl, -⟩ := h.view v k f hk e
    have eS : among f .view = taggers t (((r, f.2.1) :: H).length + 1) := by rw [OnBytes.among, ft, depth_of (a.1 ▸ a.2.2.1) sn sh fp]
    obtain ⟨said, made, base, z, u, run, h', -⟩ := h.feed hG sd (pend rfl) e a (eS ▸ o)
    refine ⟨said, made, base, z, u, _, _, run, ?_, rfl, eS ▸ hl.2.resolve_right fun c => by rw [c.1] at hd; cases hd⟩
    simpa only [ne_eq, Prod.mk.injEq, true_and] using h'
  | failed =>
    obtain ⟨t, x, v', H, a, er, kn, -, -, -, ft, fx, -, hl, -, all⟩ := h.fail v k f hk e
    subst ft fx er
    have mk : k ∈ f.1.t.parties := a.2.2.1.2.2.1
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 kn.1)
    obtain ⟨t, root, rt, -⟩ := h.based _ _ _ ep
    obtain ⟨⟨n, hn⟩, -, -, -, -, -, ls, -⟩ := h.roots _ _ _ rt
    obtain ⟨n', -, hn', -⟩ := a.2.2.2.named
    cases (Hashed.rid.inj (h.apart.eq hn hn')).1
    obtain ⟨u, ⟨e₁, e₂⟩, r⟩ := acts_shownBy (g := w.g) (K := w.K) (z := w.z) (u := w.u) (b := w.B) (a := f.1)
      ⟨h.static.stock.fallen ▸ h.static.stock, h.static.stock.fallen ▸ h.static.fallen, ls⟩ hk mk (all o k (mem_sdiff.2 ⟨mk, hk⟩)) fun r => by
        obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 (kn.2 r)
        rw [c, show y = _ from (h.static.sown _ (lookup_mem c)).1]
    refine ⟨w.B.said, w.B.made, w.B.base, w.z, u, _, _, fun d L pads => shownBy_same r rfl, ?_, rfl,
      hl.2.resolve_right fun c => by rw [c.1] at hd; cases hd⟩
    simpa only [ne_eq, Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, and_true] using h.shelf e₁ e₂
/-- The records of L open in turn. -/
theorem Wide.opens (hG : G.Ok) (sd : Sound w.g) (L : List ((Label × Dig × Party G) × Formed G)) (nd : (L.map (·.1)).Nodup)
    (h : w.Wide m (fun _ _ => False) E) (all : ∀ y ∈ L, y.1.2.2 ∉ G.corrupt ∧ w.B.formed.lookup y.1 = some y.2 ∧
      w.B.Whole y.1.1 y.1.2.1 (among y.2 y.1.1) ∧ (y.1.1 = .view → E y.1.2.1 y.1.2.2) ∧ (w.s.held.lookup y.1).isSome) :
    ∃ said made base z u new, (∀ d l pads, acts w.g (forIn L PUnit.unit fun y _ => (do
        opening y.1.1 y.1.2.1 (among y.2 y.1.1) y.1.2.2 (← match y.1.1 with | .view => plain y.1.2.2 y.2 | .failed => shownBy y.1.2.2 y.2.1)
        pure (ForInStep.yield PUnit.unit) : Deed D _)) { shell w.B d l with pads := pads } (w.z, w.u) =
      .pure ((⟨⟩, { shell w.B d l with pads := new ++ pads, said := said, made := made, base := base }), z, u)) ∧
    (w.fed' said made base z u).Wide m (fun _ _ => False) (fun v k => E v k ∧ ∀ f, ((.view, v, k), f) ∉ L) ∧
    ∀ l y v i P, new.lookup (l, y, v, i) = some P ↔ (∃ f, ((l, v, i), f) ∈ L) ∧ w.s.held.lookup (l, v, i) = some (y, P) := by
  induction L generalizing w E with
  | nil => exact ⟨_, _, _, _, _, [], fun _ _ _ => acts_pure .., by simpa using h, by simp⟩
  | cons c L ih =>
    obtain ⟨⟨l₀, v₀, k₀⟩, f₀⟩ := c
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all _ (.head _)
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨said, made, base, z, u, y₀, s, run, h', ey, hd⟩ := h.one hG sd a₁ a₂ a₃ a₄ a₅
    obtain ⟨said', made', base', z', u', new, run', h'', pd⟩ := ih (w := w.fed' said made base z u) sd nd h' fun y my =>
      let ⟨b₁, b₂, b₃, b₄, b₅⟩ := all y (.tail _ my)
      ⟨b₁, b₂, b₃, fun c => ⟨b₄ c, fun e => nj (List.mem_map.2 ⟨y, my, by rw [← e, ← c]⟩)⟩, b₅⟩
    refine ⟨said', made', base', z', u', new ++ [((l₀, y₀, v₀, k₀), shifted (w.g (.inl (.cover l₀ v₀ k₀))) (List.replicate 48 0 ++ s))],
      fun d l pads => ?_, ?_, fun l y v i P => ?_⟩
    · rw [List.forIn_cons, List.append_assoc]
      have op (b : Books D) (e : b.vault.keys = w.K) (σ) := acts_opening (g := w.g) (b := b) (K := w.K) e l₀ v₀ (among f₀ l₀) k₀ s σ
      have r := run d l pads
      subst ey
      cases l₀ <;> exact (acts_assoc ..).trans ((acts_then _ r).trans ((acts_assoc ..).trans ((acts_then _ (op _ (by exact h.static.shown) _)).trans
        ((acts_then _ (acts_pure ..)).trans (run' d l _)))))
    · refine (congrArg _ (funext₂ fun v k => propext ?_)).mp h''
      simp only [List.mem_cons, not_or, Prod.mk.injEq, and_assoc, forall_and, ne_eq]
      exact and_congr_right fun _ => and_congr_left fun _ => ⟨fun c f e => c ⟨e.1, e.2.1, e.2.2.1⟩, fun c e => c f₀ ⟨e.1, e.2.1, e.2.2, rfl⟩⟩
    · rw [List.lookup_append]
      by_cases c : (l, v, i) = (l₀, v₀, k₀)
      · cases c
        have : new.lookup (l₀, y, v₀, k₀) = none := Option.eq_none_iff_forall_ne_some.2 fun P c =>
          let ⟨⟨f, mf⟩, _⟩ := (pd ..).1 c; nj (List.mem_map.2 ⟨_, mf, rfl⟩)
        rw [this, Option.none_or, hd]
        by_cases e : y = y₀
        · subst e; rw [lookup_at]; simp
        · rw [lookup_ne fun u => e (congrArg (·.2.1) u)]; simp [Ne.symm e]
      · rw [lookup_ne fun u => c (by cases u; rfl), List.lookup_nil, Option.or_none, pd]
        exact and_congr_left fun _ => ⟨fun ⟨f, mf⟩ => ⟨f, .tail _ mf⟩, fun ⟨f, mf⟩ => ⟨f, (List.mem_cons.1 mf).resolve_left fun u => c (congrArg (·.1) u)⟩⟩
/-- Nothing waits. -/
theorem Wide.shut (h : w.Wide m (fun _ _ => False) E) (done : ∀ v k, ¬ E v k) {pads}
    (hp : ∀ l y v i P, pads.lookup (l, y, v, i) = some P ↔
      ∃ S, w.s.formed.lookup (l, v, i) = some S ∧ w.s.held.lookup (l, v, i) = some (y, P) ∧ (i ∈ G.corrupt ∨ w.s.Whole l v S)) :
    Inv { w with B := { w.B with pads := pads } } m := by
  refine ⟨{ h.static with }, h.seals pads hp, ⟨fun v j f hj u => ?_, h.fail, h.line, h.failed, h.hist, h.shape⟩, { h.tags with }, { h.phases with },
    ⟨fun rid j p hj u => ?_, h.dealt, h.roots, h.once, h.based, h.unlisted, h.single, h.marked⟩, h.procs⟩
  · obtain ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, -⟩ := h.view v j f hj u
    exact ⟨t, x, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄ id, fun o => q₅ o (done _ _)⟩
  · obtain ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, p₆⟩ := h.base rid j p hj u
    exact ⟨t, root, x, v, H, p₁, p₂, p₃, p₄, p₅, fun nf => let ⟨q₁, q₂, q₃, q₄⟩ := p₆ nf; ⟨q₁, q₂, fun v' t' x' H' => q₃ v' t' x' H' (done _ _), q₄⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
