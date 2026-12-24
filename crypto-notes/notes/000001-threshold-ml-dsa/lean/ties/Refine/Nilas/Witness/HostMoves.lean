import Refine.Nilas.Witness.Host
import Refine.Nilas.Witness.RunBytes
import Refine.Nilas.Proof.Game.All
/-! # The moves of an honest run, through the reduction and the model's host -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting} (g : Y.Table) (a : Rho × Mat) (keys : List (Bytes × Kept))

/-- Each end of the program, run through the reduction in the model's game, meets `Q`. -/
def Sure {α : Type} (p : Prog (Move Y) Move.Reply α) (t : NotesE) (m : Nilas.State Y.P Y.I)
    (Q : α → Nilas.State Y.P Y.I → Prop) : Prop :=
  ∀ v ∈ (Common.fixed g (((p.serve early t).serve (Nilas.host Y.P Y.I a) m).via (Nilas.signing Y.P Y.I keys))).support,
    Q v.1.1 v.2
variable {g a keys} {α : Type} {t : NotesE} {m : Nilas.State Y.P Y.I} {Q : α → Nilas.State Y.P Y.I → Prop}
theorem sure_pure {x : α} (h : Q x m) : Sure g a keys (pure x) t m Q := fun v hv => by
  cases (PMF.mem_support_pure_iff _ _).1 hv; exact h
theorem sure_move (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α}
    (h : ∀ v ∈ (onModel g a keys x (t, m)).support, Sure g a keys (k v.1) v.2.1 v.2.2 Q) :
    Sure g a keys (move x >>= k) t m Q := fun v hv => by
  change v ∈ (Common.fixed g ((((Prog.ask x k).serve early t).serve (Nilas.host Y.P Y.I a) m).via _)).support at hv
  simp only [Prog.serve, serve_bind, via_bind, fixed_bind] at hv
  obtain ⟨w, hw, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  exact h (w.1.1, w.1.2, w.2) ((PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩) v hv
theorem sure_of_pure (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} {r t' m'}
    (e : onModel g a keys x (t, m) = PMF.pure (r, t', m')) (h : Sure g a keys (k r) t' m' Q) :
    Sure g a keys (move x >>= k) t m Q := sure_move x fun v hv => by
  rw [e] at hv; cases (PMF.mem_support_pure_iff _ _).1 hv; exact h
theorem sure_point (x : Nilas.Point Bytes Y.row.b) {k : x.Ans → Prog (Move Y) Move.Reply α}
    (h : ∀ v, Sure g a keys (k v) t m Q) : Sure g a keys (move (.point x) >>= k) t m Q :=
  sure_of_pure (.point x) (PMF.pure_map _ _) (h (g x))
theorem got_ok (v : Bytes) : got (some (.Ok v)) = v := rfl

/-- A run with no answer so far. -/
abbrev run (g : Y.Table) (p i : ℕ) (L : Nilas.Committee Bytes) (s : Common.Pair) (op : Seed) (o : Option Nilas.Opened)
    (key : Option (Vec 6 Fq)) (nonces : ℕ → Option (Nilas.Nonce Y.P.b)) (made count : ℕ) : Nilas.Run Bytes Y.P.b :=
  ⟨p, L, g (.list L), i, s, op, (g (.share (g (.list L)) i op)).1, o, key, nonces, made, count, 0, fun _ => 0, []⟩
theorem sure_offer {p : ℕ} {x : Slice U8} {i : U8} (n : ℕ) (hn : i.val = n) {L key} {k : Said → Prog (Move Y) Move.Reply α}
    (w : ListGood (bytes x.val) ∧ (listOf (bytes x.val)).2 = Y.set) (hL : (listOf (bytes x.val)).1 = L)
    (hk : m.keys[p]? = some key) (c : p ∉ m.corrupt ∧ L.Ok ∧ L.t = Y.P.T ∧ L.key n = some key.1)
    (h : ∀ lot s op body, Sure g a keys (k (some (.Ok (List.ofFn (g (.share (g (.list L)) n op)).1 ++ bodyBytes body))))
      { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, lot, fun _ => none, []⟩), next := t.next + 1 }
      { m with runs := update m.runs m.next (some (run g p n L s op none none (fun _ => none) 0 0)), next := m.next + 1 } Q) :
    Sure g a keys (move (.offer p x i) >>= k) t m Q := sure_move _ fun v hv => by
  subst hL hn
  rw [relay_offer g a keys w, model_offer g a keys hk c] at hv
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨seed, -, π, -, _, ⟨s, -, op, -, u, hu, rfl⟩, rfl⟩ := hv
  cases (PMF.mem_support_pure_iff _ _).1 hu
  exact h (seed, π) s op _

variable {ℓ : ℕ} {y : NoteE} {z z' : Nilas.Run Bytes Y.P.b} (hy : t.runs ℓ = some y) (hz : m.runs ℓ = some z)
  (cy : y.p ∉ t.corrupt) (cz : z.p ∉ m.corrupt) {k : Said → Prog (Move Y) Move.Reply α}
include hy hz cy cz
theorem sure_open {request τ n S ds salt sum op} (hs : Short request ∧ y.stage = 0)
    (h1 : termsOf (bytes request.val) = some (terms τ, n)) (h2 : openOf Y.T ((bytes request.val).drop n) = some (S, ds, salt, sum))
    (ev : eval g (Nilas.open Y.P S ds salt sum (terms τ) z) = some (.ok op, z'))
    (h : Sure g a keys (k (some (.Ok (List.ofFn op)))) { t with runs := update t.runs ℓ (some { y with stage := 1 }) }
      { m with runs := update m.runs ℓ (some z') } Q) : Sure g a keys (move (.open ℓ request τ) >>= k) t m Q := by
  refine sure_of_pure _ ?_ h
  show below g a keys (early (.open ℓ request τ) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1, h2, ne_eq, not_true, if_false]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.open ℓ S ds salt sum (terms τ)) m).via _) = _ from
    fixed_onRun g keys hz cz ev, PMF.pure_bind]
  exact below_pure ..
theorem sure_finish {request ops msg} (hs : y.stage = 1) (h1 : openingsOf Y.T (bytes request.val) = some ops)
    (ev : eval g (Nilas.finish Y.P a ops z) = some (.ok msg, z'))
    (signs : ∀ σ ∈ (Common.fixed g ((Nilas.signBy Y.P Y.I z.p msg).via (Nilas.signing Y.P Y.I keys))).support, σ.isSome)
    (h : ∀ σ c, Sure g a keys (k (some (.Ok σ)))
      { t with runs := update t.runs ℓ (some { y with stage := 2 }), coins := (y.p, c) :: t.coins }
      { m with runs := update m.runs ℓ (some z') } Q) : Sure g a keys (move (.finish ℓ request) >>= k) t m Q := by
  refine sure_move _ fun v hv => ?_
  change v ∈ (below g a keys (early (.finish ℓ request) t) m).support at hv
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1] at hv
  rw [below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.finish ℓ ops) m).via _) =
    Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, fixed_onRun g keys hz cz ev, PMF.pure_bind] at hv
  dsimp only at hv
  rw [hz] at hv
  simp only [Option.elim] at hv
  rw [show ∀ (p : Nilas.Full Y.P Y.I _) k, (p >>= k : Nilas.Full Y.P Y.I (Except Nilas.Abort Bytes × Nilas.State Y.P Y.I)) =
    p.bind k from fun _ _ => rfl, via_bind, fixed_bind, PMF.bind_bind] at hv
  obtain ⟨σ, hσ, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.1 (signs σ hσ)
  obtain ⟨w, hw, hv⟩ := (PMF.mem_support_bind_iff _ _ _).1 hv
  cases (PMF.mem_support_pure_iff _ _).1 hw
  dsimp only at hv
  rw [below_pure] at hv
  cases (PMF.mem_support_pure_iff _ _).1 hv
  exact h _ _
theorem sure_commit {o} (hs : y.stage = 1 ∨ y.stage = 2) (ho : z.opened = some o) (hm : z.made < Y.P.cap)
    (h : ∀ lot n op pad, Sure g a keys (k (some (.Ok (List.ofFn (g (.nonce o.kid z.i op)).1 ++ padBytes (b := Y.row.b) pad))))
      { t with runs := update t.runs ℓ (some { y with
        made := y.made + 1, held := update y.held y.made (some false), nonces := update y.nonces y.made (some lot) }) }
      { m with runs := update m.runs ℓ (some { z with
        nonces := update z.nonces z.made (some ⟨n, op, (g (.nonce o.kid z.i op)).1, none⟩), made := z.made + 1 }) } Q) :
    Sure g a keys (move (.commit ℓ) >>= k) t m Q := sure_move _ fun v hv => by
  change v ∈ (below g a keys (early (.commit ℓ) t) m).support at hv
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs)] at hv
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hv
  obtain ⟨seed, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨π, -, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  have hw : (w.1.1, w.1.2, w.2) ∈ (below g a keys (passE ℓ t (ask (.commit ℓ)) (fun v => List.ofFn v.1 ++ padBytes v.2) { y with
      made := y.made + 1, held := update y.held y.made (some false), nonces := update y.nonces y.made (some (seed, π)) }
      fun _ => y) m).support := (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩
  rw [passE, below_ask] at hw
  obtain ⟨u, hu, hw⟩ := (PMF.mem_support_bind_iff _ _ _).1 hw
  obtain ⟨n, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨op, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  have ev : eval g (Nilas.commit Y.P a n op z) = some (.ok ((g (.nonce o.kid z.i op)).1,
      ShortLived.enc Y.P.b (image a.2 n) + (g (.nonce o.kid z.i op)).2), { z with
        nonces := update z.nonces z.made (some ⟨n, op, (g (.nonce o.kid z.i op)).1, none⟩), made := z.made + 1 }) := by
    simp only [Nilas.commit, ho, if_pos hm]; rfl
  cases (PMF.mem_support_pure_iff _ _).1 ((congrArg (u ∈ PMF.support ·) (fixed_onRun g keys hz cz ev)).mp hu)
  dsimp only at hw
  rw [below_pure] at hw
  rw [(PMF.mem_support_pure_iff _ _).1 hw]
  exact h (seed, π) n op _
theorem sure_reveal {n request ctx M salt ds sum op v} (hs : y.stage = 2 ∧ y.held n = some false)
    (h1 : revealOf Y.T Y.row.b (bytes request.val) = some (salt, ds, sum, bytes ctx.val, bytes M.val))
    (ev : eval g (Nilas.reveal Y.P a n salt ds sum (bytes ctx.val) (bytes M.val) z) = some (.ok op, z'))
    (hv : Nilas.Run.vouch (P := Y.P) (I := Y.I) a z' = some v)
    (h : Sure g a keys (k (some (.Ok (List.ofFn op))))
      { t with runs := update t.runs ℓ (some { y with held := update y.held n (some true) }) }
      { m with runs := update m.runs ℓ (some z'), log := (z.p, v, Nilas.formatted (bytes ctx.val) (bytes M.val)) :: m.log } Q) :
    Sure g a keys (move (.reveal ℓ n request ctx M) >>= k) t m Q := by
  refine sure_of_pure _ ?_ h
  show below g a keys (early (.reveal ℓ n request ctx M) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1, ne_eq, not_true, if_false]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.reveal ℓ n salt ds sum (bytes ctx.val) (bytes M.val))
    m).via _) = Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, fixed_onRun g keys hz cz ev,
    PMF.pure_bind]
  refine (PMF.pure_bind ..).trans ?_
  simp only [update_self, Option.bind_eq_bind, Option.bind_some, hv, hz, Option.elim]
  exact below_pure ..
theorem sure_answer {n request ops v} (hs : y.stage = 2 ∧ y.held n = some true)
    (h1 : openingsOf Y.T (bytes request.val) = some ops) (ev : eval g (Nilas.answer Y.P a n ops z) = some (.ok v, z'))
    (h : Sure g a keys (k (some (.Ok (responseBytes Y.zBits v))))
      { t with runs := update t.runs ℓ (some { y with held := update y.held n none, spent := n :: y.spent }) }
      { m with runs := update m.runs ℓ (some z') } Q) : Sure g a keys (move (.answer ℓ n request) >>= k) t m Q := by
  refine sure_of_pure _ ?_ h
  show below g a keys (early (.answer ℓ n request) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.answer ℓ n ops) m).via _) = _ from
    fixed_onRun g keys hz cz ev, PMF.pure_bind]
  exact below_pure ..
omit hy hz cy cz
theorem sure_corrupt {p key} {k : Option (Kept × List Coins × List (Drawn × (ℕ → Option Drawn))) → Prog (Move Y) Move.Reply α}
    (hk : m.keys[p]? = some key) (h : Sure g a keys (k (some (key.2, coinsOf p t.coins, List.zipWith NoteE.drawn
      ((List.range t.next).filterMap fun ℓ => (t.runs ℓ).filter (·.p = p))
      ((List.range m.next).filterMap fun ℓ => (m.runs ℓ).filter (·.p = p)))))
      { t with corrupt := p :: t.corrupt } { m with corrupt := p :: m.corrupt } Q) :
    Sure g a keys (move (.corrupt p) >>= k) t m Q := by
  refine sure_of_pure _ ?_ h
  have seq : ∀ {Q α β : Type} {R : Q → Type} (p : Prog Q R α) (f : α → Prog Q R β), p >>= f = p.bind f := fun _ _ => rfl
  simp only [onModel, early, ask, call, seq, Prog.bind, Prog.serve, Nilas.host, hk]
  exact PMF.pure_map _ _
end Refine.Nilas.Code
