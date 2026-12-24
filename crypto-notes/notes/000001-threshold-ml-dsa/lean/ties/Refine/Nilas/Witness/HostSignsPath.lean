import Refine.Nilas.Witness.HostSigns
import Refine.Nilas.Witness.HostSteps
import Nilas.Proof.Correct
/-! # The ends of a program in the model's game, move by move -/
noncomputable section
namespace Refine.Nilas.Code
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
variable {Y : Setting} (g : Y.Table) (a : Rho × Mat) (keys : List (Bytes × Kept))

/-- The ends of the program, run through the reduction in the model's game. -/
def ends {α : Type} (p : Prog (Move Y) Move.Reply α) (t : NotesE) (m : Nilas.State Y.P Y.I) :
    Set ((α × NotesE) × Nilas.State Y.P Y.I) :=
  (Common.fixed g (((p.serve early t).serve (Nilas.host Y.P Y.I a) m).via (Nilas.signing Y.P Y.I keys))).support
variable {g a keys} {α : Type} {t : NotesE} {m : Nilas.State Y.P Y.I} {v : (α × NotesE) × Nilas.State Y.P Y.I}
theorem ends_pure {x : α} : v ∈ ends g a keys (pure x) t m ↔ v = ((x, t), m) := PMF.mem_support_pure_iff _ _
theorem ends_move (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} : v ∈ ends g a keys (move x >>= k) t m ↔
    ∃ w ∈ (onModel g a keys x (t, m)).support, v ∈ ends g a keys (k w.1) w.2.1 w.2.2 := by
  change v ∈ (Common.fixed g ((((Prog.ask x k).serve early t).serve (Nilas.host Y.P Y.I a) m).via _)).support ↔ _
  simp only [Prog.serve, serve_bind, via_bind, fixed_bind, PMF.mem_support_bind_iff, onModel, PMF.mem_support_map_iff]
  exact ⟨fun ⟨w, hw, h⟩ => ⟨_, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ => ⟨w, hw, h⟩⟩
theorem ends_of_pure (x : Move Y) {k : x.Reply → Prog (Move Y) Move.Reply α} {r t' m'}
    (e : onModel g a keys x (t, m) = PMF.pure (r, t', m')) :
    v ∈ ends g a keys (move x >>= k) t m ↔ v ∈ ends g a keys (k r) t' m' := by
  simp only [ends_move, e, PMF.mem_support_pure_iff, exists_eq_left]
theorem ends_point (x : Nilas.Point Bytes Y.row.b) {k : x.Ans → Prog (Move Y) Move.Reply α} :
    v ∈ ends g a keys (move (.point x) >>= k) t m ↔ v ∈ ends g a keys (k (g x)) t m :=
  ends_of_pure (.point x) (PMF.pure_map _ _)
theorem ends_offer {p : ℕ} {x : Slice U8} {i : U8} (n : ℕ) (hn : i.val = n) {L key} {k : Said → Prog (Move Y) Move.Reply α}
    (w : ListGood (bytes x.val) ∧ (listOf (bytes x.val)).2 = Y.set) (hL : (listOf (bytes x.val)).1 = L)
    (hk : m.keys[p]? = some key) (c : p ∉ m.corrupt ∧ L.Ok ∧ L.t = Y.P.T ∧ L.key n = some key.1) :
    v ∈ ends g a keys (move (.offer p x i) >>= k) t m ↔ ∃ (l : LotE) (s : Common.Pair) (u : Seed),
      (l.2 ∈ (keeping Y.shareFrom).support ∧ s ∈ Y.row.share.support) ∧
      v ∈ ends g a keys (k (some (.Ok (List.ofFn (g (.share (g (.list L)) n u)).1 ++
          bodyBytes (image a.2 s + (g (.share (g (.list L)) n u)).2)))))
        { t with runs := update t.runs t.next (some ⟨p, 0, 0, fun _ => none, l, fun _ => none, []⟩), next := t.next + 1 }
        { m with runs := update m.runs m.next (some (run g p n L s u none none (fun _ => none) 0 0)), next := m.next + 1 } := by
  subst hL hn
  rw [ends_move, relay_offer g a keys w, model_offer g a keys hk c]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  constructor
  · rintro ⟨_, ⟨seed, -, π, hπ, _, ⟨s, hs, op, -, u, hu, rfl⟩, rfl⟩, h⟩
    cases (PMF.mem_support_pure_iff _ _).1 hu
    exact ⟨(seed, π), s, op, ⟨hπ, hs⟩, h⟩
  · rintro ⟨l, s, op, ⟨hπ, hs⟩, h⟩
    exact ⟨_, ⟨l.1, PMF.mem_support_uniformOfFintype _, l.2, hπ, _, ⟨s, hs, op, PMF.mem_support_uniformOfFintype _, _,
      (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩, rfl⟩, h⟩
theorem gives_onRun {β : Type} {ℓ : ℕ} {z : Nilas.Run Bytes Y.P.b}
    {step : Nilas.Run Bytes Y.P.b → Nilas.Code Bytes Y.P.b (Nilas.Result Bytes Y.P.b β)} {u}
    (hz : m.runs ℓ = some z) (hc : z.p ∉ m.corrupt) (h : Nilas.Gives g (step z) u) :
    Common.fixed g ((Nilas.onRun Y.P Y.I ℓ m step).via (Nilas.signing Y.P Y.I keys)) =
      PMF.pure (u.1, { m with runs := update m.runs ℓ (some u.2) }) := by
  simp only [Nilas.onRun, hz, if_neg hc]
  show Common.fixed g (Prog.via _ (Prog.bind _ _)) = _
  rw [via_bind, fixed_bind, fixed_lift, h, PMF.pure_bind]; rfl
/-- The reply to Finish and the noted coins, for the model's vouch. -/
def vouched (σ : Option Bytes) : Said := some (σ.elim (.Err .Identity) fun x => .Ok (x.drop 32))
def coined (p : ℕ) (σ : Option Bytes) (l : List (ℕ × Coins)) : List (ℕ × Coins) := σ.elim l fun x => (p, fix 32 x) :: l

variable {ℓ : ℕ} {y : NoteE} {z z' : Nilas.Run Bytes Y.P.b} (hy : t.runs ℓ = some y) (hz : m.runs ℓ = some z)
  (cy : y.p ∉ t.corrupt) (cz : z.p ∉ m.corrupt) {k : Said → Prog (Move Y) Move.Reply α}
include hy hz cy cz
theorem ends_open {request τ n S ds salt sum op} (hs : Short request ∧ y.stage = 0)
    (h1 : termsOf (bytes request.val) = some (terms τ, n)) (h2 : openOf Y.T ((bytes request.val).drop n) = some (S, ds, salt, sum))
    (ev : Nilas.Gives g (Nilas.open Y.P S ds salt sum (terms τ) z) (.ok op, z')) :
    v ∈ ends g a keys (move (.open ℓ request τ) >>= k) t m ↔ v ∈ ends g a keys (k (some (.Ok (List.ofFn op))))
      { t with runs := update t.runs ℓ (some { y with stage := 1 }) } { m with runs := update m.runs ℓ (some z') } := by
  refine ends_of_pure _ ?_
  show below g a keys (early (.open ℓ request τ) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1, h2, ne_eq, not_true, if_false]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.open ℓ S ds salt sum (terms τ)) m).via _) = _ from
    gives_onRun hz cz ev, PMF.pure_bind]
  exact below_pure ..
theorem ends_finish {request ops msg} (hs : y.stage = 1) (h1 : openingsOf Y.T (bytes request.val) = some ops)
    (ev : Nilas.Gives g (Nilas.finish Y.P a ops z) (.ok msg, z')) :
    v ∈ ends g a keys (move (.finish ℓ request) >>= k) t m ↔ ∃ σ : Option Bytes,
      σ ∈ (Common.fixed g ((Nilas.signBy Y.P Y.I z.p msg).via (Nilas.signing Y.P Y.I keys))).support ∧
      v ∈ ends g a keys (k (vouched σ)) { t with runs := update t.runs ℓ (some { y with stage := 2 }), coins := coined y.p σ t.coins }
        { m with runs := update m.runs ℓ (some z') } := by
  have law : onModel g a keys (.finish ℓ request) (t, m) = (Common.fixed g ((Nilas.signBy Y.P Y.I z.p msg).via
      (Nilas.signing Y.P Y.I keys))).bind fun σ => PMF.pure (vouched σ,
        { t with runs := update t.runs ℓ (some { y with stage := 2 }), coins := coined y.p σ t.coins },
        { m with runs := update m.runs ℓ (some z') }) := by
    show below g a keys (early (.finish ℓ request) t) m = _
    simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1]
    rw [below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.finish ℓ ops) m).via _) =
      Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, gives_onRun hz cz ev, PMF.pure_bind]
    dsimp only
    rw [hz]
    simp only [Option.elim_some]
    rw [show ∀ (p : Nilas.Full Y.P Y.I _) k, (p >>= k : Nilas.Full Y.P Y.I (Except Nilas.Abort Bytes × Nilas.State Y.P Y.I)) =
      p.bind k from fun _ _ => rfl, via_bind, fixed_bind, PMF.bind_bind]
    refine congrArg _ (funext fun σ => (PMF.pure_bind ..).trans ?_)
    cases σ
    · simp only [Option.elim_none, refuseE, if_true]; exact below_pure ..
    · exact below_pure ..
  rw [ends_move, law]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, h⟩ => ⟨σ, hσ, h⟩, fun ⟨σ, hσ, h⟩ => ⟨_, ⟨σ, hσ, rfl⟩, h⟩⟩
theorem ends_commit {o} (hs : y.stage = 1 ∨ y.stage = 2) (ho : z.opened = some o) (hm : z.made < Y.P.cap) :
    v ∈ ends g a keys (move (.commit ℓ) >>= k) t m ↔ ∃ (l : LotE) (n : Common.Pair) (u : Seed),
      (l.2 ∈ (keeping Y.nonceFrom).support ∧ n ∈ Y.row.nonce.support) ∧
      v ∈ ends g a keys (k (some (.Ok (List.ofFn (g (.nonce o.kid z.i u)).1 ++
          padBytes (b := Y.row.b) (ShortLived.enc Y.P.b (image a.2 n) + (g (.nonce o.kid z.i u)).2)))))
        { t with runs := update t.runs ℓ (some { y with
          made := y.made + 1, held := update y.held y.made (some false), nonces := update y.nonces y.made (some l) }) }
        { m with runs := update m.runs ℓ (some { z with
          nonces := update z.nonces z.made (some ⟨n, u, (g (.nonce o.kid z.i u)).1, none⟩), made := z.made + 1 }) } := by
  have law : onModel g a keys (.commit ℓ) (t, m) = (unif Dig).bind fun seed => (keeping Y.nonceFrom).bind fun π =>
      Y.row.nonce.bind fun n => (unif Seed).bind fun u => PMF.pure (some (.Ok (List.ofFn (g (.nonce o.kid z.i u)).1 ++
          padBytes (b := Y.row.b) (ShortLived.enc Y.P.b (image a.2 n) + (g (.nonce o.kid z.i u)).2))),
        { t with runs := update t.runs ℓ (some { y with
          made := y.made + 1, held := update y.held y.made (some false), nonces := update y.nonces y.made (some (seed, π)) }) },
        { m with runs := update m.runs ℓ (some { z with
          nonces := update z.nonces z.made (some ⟨n, u, (g (.nonce o.kid z.i u)).1, none⟩), made := z.made + 1 }) }) := by
    show below g a keys (early (.commit ℓ) t) m = _
    simp only [early, onNoteE, hy, if_pos (And.intro cy hs)]
    refine (PMF.map_bind ..).trans (congrArg _ (funext fun seed => (PMF.map_bind ..).trans (congrArg _ (funext fun π => ?_))))
    show below g a keys (passE ..) m = _
    rw [passE, below_ask]
    refine (PMF.bind_bind ..).trans (congrArg _ (funext fun n => (PMF.bind_bind ..).trans (congrArg _ (funext fun u => ?_))))
    refine (congrArg (PMF.bind · _) (gives_onRun hz cz (Nilas.commit_passes Y.P g a n u ho hm))).trans ((PMF.pure_bind ..).trans ?_)
    exact below_pure ..
  rw [ends_move, law]
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨fun ⟨_, ⟨seed, _, π, hπ, n, hn, u, _, rfl⟩, h⟩ => ⟨(seed, π), n, u, ⟨hπ, hn⟩, h⟩, fun ⟨l, n, u, ⟨hπ, hn⟩, h⟩ =>
    ⟨_, ⟨l.1, PMF.mem_support_uniformOfFintype _, l.2, hπ, n, hn, u, PMF.mem_support_uniformOfFintype _, rfl⟩, h⟩⟩
theorem ends_reveal {n request ctx M salt ds sum op w} (hs : y.stage = 2 ∧ y.held n = some false)
    (h1 : revealOf Y.T Y.row.b (bytes request.val) = some (salt, ds, sum, bytes ctx.val, bytes M.val))
    (ev : Nilas.Gives g (Nilas.reveal Y.P a n salt ds sum (bytes ctx.val) (bytes M.val) z) (.ok op, z'))
    (hv : Nilas.Run.vouch (P := Y.P) (I := Y.I) a z' = some w) :
    v ∈ ends g a keys (move (.reveal ℓ n request ctx M) >>= k) t m ↔ v ∈ ends g a keys (k (some (.Ok (List.ofFn op))))
      { t with runs := update t.runs ℓ (some { y with held := update y.held n (some true) }) }
      { m with runs := update m.runs ℓ (some z'), log := (z.p, w, Nilas.formatted (bytes ctx.val) (bytes M.val)) :: m.log } := by
  refine ends_of_pure _ ?_
  show below g a keys (early (.reveal ℓ n request ctx M) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1, ne_eq, not_true, if_false]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.reveal ℓ n salt ds sum (bytes ctx.val) (bytes M.val))
    m).via _) = Common.fixed g (Prog.via _ (Prog.bind _ _)) from rfl, via_bind, fixed_bind, gives_onRun hz cz ev,
    PMF.pure_bind]
  refine (PMF.pure_bind ..).trans ?_
  simp only [update_self, Option.bind_eq_bind, Option.bind_some, hv, hz, Option.elim]
  exact below_pure ..
theorem ends_answer {n request ops w} (hs : y.stage = 2 ∧ y.held n = some true)
    (h1 : openingsOf Y.T (bytes request.val) = some ops) (ev : Nilas.Gives g (Nilas.answer Y.P a n ops z) (.ok w, z')) :
    v ∈ ends g a keys (move (.answer ℓ n request) >>= k) t m ↔ v ∈ ends g a keys (k (some (.Ok (responseBytes Y.zBits w))))
      { t with runs := update t.runs ℓ (some { y with held := update y.held n none, spent := n :: y.spent }) }
      { m with runs := update m.runs ℓ (some z') } := by
  refine ends_of_pure _ ?_
  show below g a keys (early (.answer ℓ n request) t) m = _
  simp only [early, onNoteE, hy, if_pos (And.intro cy hs), h1]
  rw [passE, below_ask, show Common.fixed g ((Nilas.host Y.P Y.I a (.answer ℓ n ops) m).via _) = _ from
    gives_onRun hz cz ev, PMF.pure_bind]
  exact below_pure ..
end Refine.Nilas.Code
