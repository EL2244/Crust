import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreFallDefs
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreSealing
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStopCore
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows lookup_mem lookup_at lookup_ne)
variable {G : Setup} {α β : Type} {W : Gear G}
variable [Bad] {E : Dig → Party G → Prop}
variable {w : Both W} {m : ℕ} {j : Party G}
theorem run_lifts (f : α → Deeds G β) (l : List α) (b : Books W) : (l.mapM fun a => (liftM (f a) : Work W β)).run b = (·, b) <$> l.mapM f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    show (f a >>= fun x => pure (x, b)) >>= _ = _
    rw [LawfulMonad.bind_assoc, _root_.map_bind]
    refine congrArg (f a >>= ·) (funext fun x => ?_)
    rw [pure_bind, _root_.map_bind]
    show (l.mapM fun a => (liftM (f a) : Work W β)).run b >>= _ = _
    rw [ih, bind_map_left]; rfl
/-- The disclosure reads the failed sessions and the chest of the books alone. -/
theorem shownBy_same {g : Fix G} {k : Party G} {a : Seat G} {b b' : Books W} {σ s σ'} (r : acts g (shownBy k a) b σ = .pure ((s, b), σ'))
    (e : b'.failed = b.failed) (e' : b'.chest = b.chest) : acts g (shownBy k a) b' σ = .pure ((s, b'), σ') := by
  have one (b : Books W) : (shownBy k a : Work W _).run b = (·, b) <$> (do
      let seeds ← (places a.proc.t k).mapM fun c => (if (b.failed.lookup (a.proc.rid, k)).isSome then aid (.showSeed (a.proc.sown k) c) else pure 0 : Deeds G _)
      pure (disclosure seeds (← (partners a.proc.t k).mapM fun j => b.runKey k a.ring j a.proc.rid))) := by
    show StateT.run (m := Deeds G) (List.mapM _ (places a.proc.t k)) b >>= _ = _
    rw [run_lifts, bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun x => ?_)
    show StateT.run (m := Deeds G) (List.mapM _ (partners a.proc.t k)) b >>= _ = _
    rw [run_lifts, bind_map_left, _root_.map_bind]; rfl
  have : (shownBy k a : Work W _).run b' = (fun y => (y.1, b')) <$> (shownBy k a : Work W _).run b := by
    rw [one, one, Functor.map_map]; simp only [Books.runKey, e, under_chest e']
  rw [acts, this]; exact rights_map _ r
namespace Both
/-- The shelf shows more names. -/
theorem Wide.shelf {N} (h : w.Wide m N E) {u : Shelf G} (e : u.sown = w.u.sown) (gr : OnBytes.Core.Grown (narrow w.g) w.u u) : Wide { w with u := u } m N E := by
  have st := h.static.stock.grown gr
  obtain ⟨_, _, _, _, _, _, _⟩ := u
  obtain ⟨-, l, -, -⟩ := gr
  dsimp only at e l; subst e l
  exact { h with
    static := { h.static with stock := st }, names := { h.names with }, stores := { h.stores with }, tags := { h.tags with }, phases := { h.phases with }
    seals := fun pads hp => { h.seals pads hp with } }
/-- The disclosure of a standing party whose session has failed. -/
theorem Wide.discloses {N} (h : w.Wide m N E) {k o v H} {a : Seat G} (at' : w.At k o v H) (bt : isBatch o.t) (kn : w.Known o) (fo : Follows k o a)
    (fl : (w.B.failed.lookup (o.x.rid, k)).isSome) : ∃ u, u.sown = w.u.sown ∧ OnBytes.Core.Grown (narrow w.g) w.u u ∧
      acts w.g (shownBy k a) w.B w.σ = .pure ((disclosed w.g w.K o, w.B), w.d, w.z, u, w.used) := by
  have mk : k ∈ o.t.parties := everyone_batch bt ▸ at'.2.2.2.1
  obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 ((h.dealt _).1 (kn.1 (at'.1 ▸ mk)))
  obtain ⟨t, root, rt, -⟩ := h.based _ _ _ ep
  obtain ⟨⟨n, hn⟩, -, -, -, -, -, ls⟩ := h.roots _ _ _ rt
  obtain ⟨_, _, -, hn', -⟩ := at'.named
  obtain rfl : t = o.t := (Hashed.rid.inj (h.apart.seen.eq hn hn')).1
  have kr := keyring h.static h.names h.stores h.apart.1 at' bt ls
  have er : a.proc.rid = o.x.rid := by rw [← fo.2.1]; rfl
  obtain ⟨u, ⟨e₁, e₂⟩, r⟩ := acts_shownBy (b := w.B) (d := w.d) (z := w.z) (used := w.used) (a := a) (by rw [h.static.chest, fo.2.2, fo.1, er]; exact kr)
    at'.2.1 (fo.1 ▸ mk) (er ▸ fl) fun c => by
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (kn.2 bt (at'.1 ▸ fo.1 ▸ c))
      rw [fo.2.1, e, show y = _ from (h.static.sown _ (lookup_mem e)).1]
  exact ⟨u, e₁, e₂, shownOf_eq fo ▸ r⟩
/-- One record opens. -/
theorem Wide.opensOne (hG : G.Ok) (sd : Sound w.g) (h : w.Wide m (fun _ _ => False) E) {l v k f} (hk : k ∉ G.corrupt) (e : w.B.formed.lookup (l, v, k) = some f)
    (fr : w.B.Free ((l, v, k), f)) (pend : l = .view → E v k) (hd : (w.s.held.lookup (l, v, k)).isSome) :
    ∃ said made dealt base σ s, (∀ d L pads, acts w.g (match l with | .view => plain k f | .failed => shownBy k f.seat) (cased w.B d L pads) w.σ =
      .pure ((s, cased (w.fed' said made dealt base σ).B d L pads), σ)) ∧
    (w.fed' said made dealt base σ).Wide m (fun _ _ => False) (fun v' k' => E v' k' ∧ (Label.view, v', k') ≠ (l, v, k)) ∧ Uses w.B.chest k f.seat.ring ∧
    w.s.held.lookup (l, v, k) = some (sum w.g w.K k f.seat.ring l v (among f l), shifted (cellAt w.g (.cover l v k)) (List.replicate 48 0 ++ s)) := by
  cases l with
  | view =>
    obtain ⟨o, r, H, a, -, -, sn, -, -, fo, -, -, fp, sh, -, -, hl, -⟩ := h.view v k f hk e
    have b : f.seat.proc.memory.batch.isSome := by
      have := (Core.Sent.stage a.2.2.1 a.mem sn).2.2.2.2.1
      rcases sh.batch with ⟨e, -⟩ | ⟨_, _, -, e, -⟩
      · rw [show (runAt W w.g w.K o _).2.batch = none from e] at this; cases this
      · rw [e]; rfl
    have eS : among f .view = tagging o.t (((r, f.handed, v) :: H).length + 1) := by simp [among, fo.1, Proc.depth, b, fp]
    obtain ⟨said, made, dealt, base, σ, run, h', -⟩ := h.feed hG sd (pend rfl) e a (eS ▸ fo.2.2 ▸ fr)
    refine ⟨said, made, dealt, base, σ, _, run, ?_, fo.2.2 ▸ h.static.uses a.uses, by
      rw [eS, fo.2.2]; exact hl.2.resolve_right fun c => by rw [c.1] at hd; cases hd⟩
    simpa only [ne_eq, Prod.mk.injEq, true_and] using h'
  | failed =>
    obtain ⟨o, v', H, a, bt, er, kn, -, -, -, fo, -, hl, -, all⟩ := h.fail v k f hk e
    subst er
    have eS : among f .failed = o.t.parties := by rw [among, fo.1]
    obtain ⟨u, e₁, e₂, r⟩ := h.discloses a bt kn fo (all (eS ▸ fr) k (mem_sdiff.2 ⟨everyone_batch bt ▸ a.2.2.2.1, hk⟩))
    refine ⟨w.B.said, w.B.made, w.B.dealt, w.B.base, (w.d, w.z, u, w.used), _, fun d L pads => shownBy_same r rfl rfl, ?_, fo.2.2 ▸ h.static.uses a.uses, by
      rw [eS, fo.2.2]; exact hl.2.resolve_right fun c => by rw [c.1] at hd; cases hd⟩
    simpa only [ne_eq, Prod.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, and_true] using h.shelf e₁ e₂
/-- The records of L open in turn. -/
theorem Wide.opens (hG : G.Ok) (sd : Sound w.g) (L : List (Entry G)) (nd : (L.map (·.1)).Nodup) (h : w.Wide m (fun _ _ => False) E)
    (all : ∀ y ∈ L, y.1.2.2 ∉ G.corrupt ∧ w.B.formed.lookup y.1 = some y.2 ∧ w.B.Free y ∧ (y.1.1 = .view → E y.1.2.1 y.1.2.2) ∧ (w.s.held.lookup y.1).isSome) :
    ∃ said made dealt base σ new, (∀ d l pads, acts w.g (forIn L PUnit.unit fun y _ => (do
        opening y.1.1 y.1.2.1 (among y.2 y.1.1) y.1.2.2 y.2.seat.ring (← match y.1.1 with | .view => plain y.1.2.2 y.2 | .failed => shownBy y.1.2.2 y.2.seat)
        pure (ForInStep.yield PUnit.unit) : Work W _)) (cased w.B d l pads) w.σ =
      .pure ((⟨⟩, cased (w.fed' said made dealt base σ).B d l (new ++ pads)), σ)) ∧
    (w.fed' said made dealt base σ).Wide m (fun _ _ => False) (fun v k => E v k ∧ ∀ f, ((.view, v, k), f) ∉ L) ∧
    ∀ l y v i P, new.lookup (l, y, v, i) = some P ↔ (∃ f, ((l, v, i), f) ∈ L) ∧ w.s.held.lookup (l, v, i) = some (y, P) := by
  induction L generalizing w E with
  | nil => exact ⟨_, _, _, _, _, [], fun _ _ _ => acts_pure .., by simpa using h, by simp⟩
  | cons c L ih =>
    obtain ⟨⟨l₀, v₀, k₀⟩, f₀⟩ := c
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := all _ (.head _)
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨said, made, dealt, base, σ, s, run, h', us, hd⟩ := h.opensOne hG sd a₁ a₂ a₃ a₄ a₅
    obtain ⟨said', made', dealt', base', σ', new, run', h'', pd⟩ := ih (w := w.fed' said made dealt base σ) sd nd h' fun y my =>
      let ⟨b₁, b₂, b₃, b₄, b₅⟩ := all y (.tail _ my)
      ⟨b₁, b₂, by obtain ⟨⟨l, _, _⟩, _⟩ := y; cases l <;> exact b₃, fun c => ⟨b₄ c, fun e => nj (List.mem_map.2 ⟨y, my, by rw [← e, ← c]⟩)⟩, b₅⟩
    generalize ey : sum w.g w.K k₀ f₀.seat.ring l₀ v₀ (among f₀ l₀) = y₀ at hd
    refine ⟨said', made', dealt', base', σ', new ++ [((l₀, y₀, v₀, k₀), shifted (cellAt w.g (.cover l₀ v₀ k₀)) (List.replicate 48 0 ++ s))],
      fun d l pads => ?_, ?_, fun l y v i P => ?_⟩
    · rw [List.forIn_cons, List.append_assoc]
      have op (b : Books W) (e : Shows w.g b w.K) (e' : Uses b.chest k₀ f₀.seat.ring) (σ) := acts_opening (g := w.g) (b := b) (K := w.K) e e' l₀ v₀ (among f₀ l₀) s σ
      have r := run d l pads
      subst ey
      cases l₀ <;> exact (acts_assoc ..).trans ((acts_then _ r).trans ((acts_assoc ..).trans ((acts_then _ (op _ (by exact h.static.shown) (by exact us) _)).trans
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
theorem Wide.shut (h : w.Wide m (fun _ _ => False) E) (done : ∀ v k, ¬ E v k) {pads} (hp : w.Padded pads) : Inv { w with B := { w.B with pads := pads } } m := by
  refine ⟨{ h.static with }, { h.names with }, { h.stores with }, h.seals pads hp, ⟨fun v j f hj u => ?_, h.fail, h.line, h.failed, h.hist, h.shape⟩, { h.tags with },
    { h.phases with }, ⟨fun rid j p hj u => ?_, h.dealt, h.roots, h.sids, h.once, h.based, h.unlisted, h.single⟩, h.procs⟩
  · obtain ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈, q₉, -⟩ := h.view v j f hj u
    refine ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅, q₆ id, q₇, ?_⟩
    split_ifs with op
    exacts [q₉ op (done _ _), q₈ op]
  · obtain ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := h.base rid j p hj u
    exact ⟨o, root, v, H, p₁, p₂, p₃, p₄, p₅, p₆, fun nf => let ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf; ⟨q₁, q₂, q₃, fun v' o' H' => q₄ v' o' H' (done _ _), q₅⟩⟩
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
