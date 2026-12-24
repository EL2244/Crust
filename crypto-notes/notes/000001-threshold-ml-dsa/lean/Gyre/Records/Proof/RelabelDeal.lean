import Gyre.Records.Proof.RelabelBits
/-! # A dealing in game 3 and in game 4 -/
noncomputable section
namespace Gyre.Records.Shape
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask rowsOf dealt slice pick)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {wd : Batch p π → Script p π → ℕ} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}

theorem RR_each {n : ℕ} {c : Fin n → Sim p π α} {v : Fin n → α} (e : ∀ i, RR g (c i) u = .pure (v i, u)) : RR g (each n c) u = .pure (v, u) := by
  induction n with
  | zero => exact (RR_pure ..).trans (congrArg (fun a => PMF.pure (a, u)) (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each_succ, RR_bind, e 0, PMF.pure_bind, RR_bind, ih fun i => e i.succ, PMF.pure_bind, RR_pure]
    exact congrArg (fun a => PMF.pure (a, u)) (Fin.cons_self_tail v)
def issued (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (k coins : Party p → Key) (mine : Rows p Fq) (h : Head p π) : Proc p π :=
  { x with members := some (M, e), out := k, coins, own := some h, mine }
theorem publish_eq (x : Proc p π) (M e links k coins mine κ item gamma sigma) : publish enc x M e links k coins mine κ item gamma sigma =
    wiring x M links k κ item >>= fun w => gamma w >>= fun γ => use (.sign x.party (enc (.head (x.job, M) ⟨w, sigma γ, γ⟩))) >>= fun σ =>
      pure ({ head := some ⟨w, sigma γ, γ⟩, sigs := fun _ => σ }, issued x M e k coins mine ⟨w, sigma γ, γ⟩) := rfl
def after' (ω : Coins p) (com : Committee p) (n : ℕ) (r : ℕ) (item : Party p → Rows p Fq) (x' : Proc p π) (s : Shadow p π) : Shadow p π := { s with
  state := { s.state with procs := s.state.procs.set n x' }
  items := update s.items n item
  known := update s.known n fun l => if l ∈ p.C ∩ com.members then some fun t => com.at (trim r (dealt ω com n) t) l else none }
variable (z wd keys ω enc) in
def dealEnd (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (coins : Party p → Key)
    (links : Party p → Option (Bool × π.kem.CT × Key)) (r : ℕ)
    (γ : Ext Fq) (v : Party p → Rows p Fq) : Sim p π (Option (Sent p π × Digest)) :=
  (each p.N fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)) >>= fun κ =>
  run z wd (publish enc x M e links (keys n) coins (fun t => x.job.com.at (trim r (dealt ω x.job.com n) t) x.party) κ (gaps (x.job, M) x.party v) (fun _ => pure γ) fun γ => (header r (dealt ω x.job.com n) γ).sigma) >>= fun y =>
  modify (after' ω x.job.com n r (gaps (x.job, M) x.party v) y.2) >>= fun _ => pure (some (y.1, κ (anchor x.job.com M x.party)))
variable (z wd keys ω enc) in
def dealRest (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (coins : Party p → Key)
    (links : Party p → Option (Bool × π.kem.CT × Key)) :
    Sim p π (Option (Sent p π × Digest)) := (batch (x.job, M)).run >>= fun o => o.elim (pure none) fun sid =>
  idealG (sid, .inl (x.party, none)) >>= fun γ => StateT.lift (sample (unif (Party p → Rows p Fq))) >>= fun v =>
  dealEnd wd keys enc z ω n x M e coins links (rowsOf sid) γ v
theorem dealDeep_eq (Γ H E n x M e a b) : dealDeep z keys ω enc Γ H E n x M e a b f =
    deep (StateT.lift (sample (unif (Party p → Key))) >>= fun coins => run z (widthOf Γ H E) (checkList enc f.shadow.state.seeds n x M e a b coins) >>= fun o =>
      o.elim (pure none) (dealRest (widthOf Γ H E) keys enc z ω n x M e coins)) f >>= fun y =>
      pure (y.1.elim ({}, y.2) fun w => (w.1, { y.2 with clash := y.2.clash ∨ ∃ x ∈ f.loose, w.2 ∈ x.names })) := by
  unfold dealDeep
  refine congrArg (deep · f >>= _) (congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun o => ?_)))
  cases o; · rfl
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  cases o <;> rfl
theorem adds_end (n) (x : Proc p π) (M e coins links r γ v) : Gains (dealEnd wd keys enc z ω n x M e coins links r γ v) :=
  .bind (.each fun _ => .hidden _) fun _ => .bind (.run ..) fun _ => .bind (.change fun _ => Gains.refl _) fun _ => .pure _
theorem adds_rest (n) (x : Proc p π) (M e coins links) : Gains (dealRest wd keys enc z ω n x M e coins links) :=
  .bind (Gains'.batch _).run fun _ => .elim _ (.pure _) fun _ => .bind (.idealG _) fun _ => .bind (.lift _) fun _ => adds_end ..
def kappas (g : Whole p π) (keys : ℕ → Party p → Key) (n : ℕ) (sid : Batch p π) (j l : Party p) : Digest := gPriv g (.kappa (keys n l) sid j l)
/-- The end of a dealing in game 4, as one signature. -/
theorem end_right (n) (x : Proc p π) (M e coins links r γ v) {Rel : α → _ → Prop} {A : PMF α}
    (h : ∀ l' gf, (∀ y ∈ u.1.loose, y ∈ l') → let κ := kappas g keys n (x.job, M) x.party
      let hd : Head p π := ⟨wired g z x M links (keys n) κ (gaps (x.job, M) x.party v), (header r (dealt ω x.job.com n) γ).sigma, γ⟩
      Coupled Rel 1 0 A ((Env.closed.law (service p.C True True z (.sign x.party (enc (.head (x.job, M) hd))) u.1.shadow.book)).map fun a =>
        (some ({ head := some hd, sigs := fun _ => a.1 }, κ (anchor x.job.com M x.party)), ⟨after' ω x.job.com n r (gaps (x.job, M) x.party v)
          (issued x M e (keys n) coins (fun t => x.job.com.at (trim r (dealt ω x.job.com n) t) x.party) hd) { u.1.shadow with book := a.2 }, l', u.1.clash, gf⟩, u.2))) :
    Coupled Rel 1 0 A (RR g (dealEnd wd keys enc z ω n x M e coins links r γ v) u) := by
  have calm (κ) : Calm (publish enc x M e links (keys n) coins (fun t => x.job.com.at (trim r (dealt ω x.job.com n) t) x.party) κ (gaps (x.job, M) x.party v) (fun _ => pure γ)
      fun γ => (header r (dealt ω x.job.com n) γ).sigma) := by
    rw [publish_eq]
    refine (Path.each' fun l => ?_).bind fun _ _ => ⟨trivial, fun _ _ => trivial⟩
    cases links l; trivial; exact ⟨trivial, fun _ _ => trivial⟩
  rw [dealEnd, RR_bind, RR_each (v := kappas g keys n (x.job, M) x.party) fun l => by
    rw [RR_hidden, host_flat (by trivial), PMF.pure_map]; rfl, PMF.pure_bind, RR_bind, ← (calm _).run (ω := ω) (gf := 0), RR_trueRun, publish_eq,
    lawWith_seq, PMF.bind_bind]
  refine Coupled.of_right fun w hw => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := wiring_right keys _ _ _ _ _ _ w hw
  have := h _ w.2.1.gifts h5
  rw [pure_bind, use, lawWith_call_seq, RR_use, PMF.bind_map, PMF.bind_bind, h1, h2, h3]
  simp only [comp, lawWith_pure, PMF.pure_bind, RR_bind, RR_modify, RR_pure, h4]
  exact this
theorem body_left {m : Mem p π} (hr : p.rows ≤ 2 ^ 24) {n} {x : Proc p π} (ok : x.job.com.Ok) {M : Members p}
    (sub : ∀ l, (M l).isSome → l ∈ x.job.com.members) (hM : x.job.com.f + 1 ≤ #{i | (M i).isSome}) (hj : M x.party = some n)
    (dr : ∀ l, drawn keys (x.job, M) x.party l = some (keys n l)) (e links coins v t) (hs : m.streams n = streamsOf (dealt ω x.job.com n) (x.job, M) x.party v) :
    lawWith (hostL g keys z m) (body enc keys n x M e links coins) t = lawWith (hostL g keys z m)
      (publish enc x M e links (keys n) coins (fun t => x.job.com.at (trim (Batch.rows (x.job, M)) (dealt ω x.job.com n) t) x.party) (kappas g keys n (x.job, M) x.party)
        (gaps (x.job, M) x.party v)
        (fun w => ask (.deal (x.job, M) x.party w)) fun γ => (header (Batch.rows (x.job, M)) (dealt ω x.job.com n) γ).sigma) t := by
  rw [body, lawWith_seq, each_det (v := kappas g keys n (x.job, M) x.party) fun l => by
    rw [ask, lawWith_call, hostL, serving, LL_map]
    simp only [look, dr, true_or, and_self]
    rw [LL_ite (by trivial), if_pos trivial, PMF.pure_map, PMF.pure_map]; rfl, PMF.pure_bind, lawWith_seq,
    each_det (v := fun l => trim (Batch.rows (x.job, M)) (streamsOf (dealt ω x.job.com n) (x.job, M) x.party v l)) fun l => by
      rw [lawWith_map, ask, lawWith_call, hostL, serving, LL_map]
      simp only [look, dr, true_or, and_self, if_true, hj, Option.getD_some, hs]
      rw [LL_map, LL_priv, host_flat (by trivial), PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      exact congrArg (fun a => PMF.pure (a, t)) (spread_inlay (min_le_left ..) hr ..), PMF.pure_bind, closing_eq ok sub hM]
end Gyre.Records.Shape
