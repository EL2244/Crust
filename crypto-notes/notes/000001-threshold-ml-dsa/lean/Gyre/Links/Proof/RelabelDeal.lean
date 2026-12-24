import Gyre.Links.Proof.RelabelBits
/-! # A dealing in game 3 and in game 4 -/
noncomputable section
namespace Gyre.Links.Shape
open Common Gyre.Circuit Gyre.Engine Classical Finset Function
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β γ : Type} {g : Whole p π} {keys : ℕ → Party p → Key} {enc : Text p π → Bytes}
  {z : Seeds p.N π} {ω : Coins p} {m : Mem p π} {f : Full p π} {T U : Big p π} {u : Full p π × Big p π}

theorem each_det {Q σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {n : ℕ} {c : Fin n → Prog Q R α} {v : Fin n → α} {t : σ}
    (e : ∀ i, lawWith h (c i) t = .pure (v i, t)) : lawWith h (each n c) t = .pure (v, t) := by
  induction n with
  | zero => exact congrArg (fun a => PMF.pure (a, t)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, ih fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun a => PMF.pure (a, t)) (Fin.cons_self_tail v)
theorem RR_each {n : ℕ} {c : Fin n → Sim p π α} {v : Fin n → α} (e : ∀ i, RR g (c i) u = .pure (v i, u)) : RR g (each n c) u = .pure (v, u) := by
  induction n with
  | zero => exact (RR_pure ..).trans (congrArg (fun a => PMF.pure (a, u)) (Subsingleton.elim _ _))
  | succ n ih =>
    rw [each_succ, RR_bind, e 0, PMF.pure_bind, RR_bind, ih fun i => e i.succ, PMF.pure_bind, RR_pure]
    exact congrArg (fun a => PMF.pure (a, u)) (Fin.cons_self_tail v)
def dealt (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key)) (k : Party p → Key)
    (h : Head p π) : Proc p π := { x with
  members := some (M, e), out := k, own := some h
  fresh := (List.finRange p.N).filterMap fun l => (links l).bind fun e => if e.1 then some e.2.2 else none }
theorem publish_eq (x : Proc p π) (M e links k κ item gamma sigma) : publish enc x M e links k κ item gamma sigma =
    wiring x M links k κ item >>= fun w => gamma w >>= fun γ => use (.sign x.party (enc (.head (x.job, M) ⟨w, sigma γ, γ⟩))) >>= fun σ =>
      pure ({ head := some ⟨w, sigma γ, γ⟩, sigs := fun _ => σ }, dealt x M e links k ⟨w, sigma γ, γ⟩) := rfl
def after' (ω : Coins p) (n : ℕ) (r : ℕ) (item : Party p → Rows p Fq) (x' : Proc p π) (s : Shadow p π) : Shadow p π := { s with
  state := { s.state with procs := s.state.procs.set n x' }
  items := update s.items n item
  known := update s.known n fun l => if l ∈ p.C then some fun t => (trim r (ω.of n) t).at l else none }
variable (z keys ω enc) in
def dealEnd (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key)) (r : ℕ)
    (γ : Ext Fq) (v : Party p → Rows p Fq) : Sim p π (Option (Sent p π × Digest)) :=
  (each p.N fun l => hidden (.kappa (keys n l) (x.job, M) x.party l)) >>= fun κ =>
  run z (publish enc x M e links (keys n) κ (trim r ∘ gaps (x.job, M) x.party v) (fun _ => pure γ) fun γ => (header r (ω.of n) γ).sigma) >>= fun y =>
  modify (after' ω n r (gaps (x.job, M) x.party v) y.2) >>= fun _ => pure (some (y.1, κ x.party))
variable (z keys ω enc) in
def dealRest (n : ℕ) (x : Proc p π) (M : Members p) (e : Party p → π.kem.EK) (links : Party p → Option (Bool × π.kem.CT × Key)) :
    Sim p π (Option (Sent p π × Digest)) := (batch (x.job, M)).run >>= fun o => o.elim (pure none) fun sid =>
  idealG (sid, .inl (x.party, none)) >>= fun γ => StateT.lift (sample (unif (Party p → Rows p Fq))) >>= fun v =>
  dealEnd keys enc z ω n x M e links (rowsOf sid) γ v
theorem dealDeep_eq (n x M e a b) : dealDeep z keys ω enc n x M e a b f =
    deep (run z (checkList enc n x M e a b) >>= fun o => o.elim (pure none) (dealRest keys enc z ω n x M e)) f >>= fun y =>
      pure (y.1.elim ({}, y.2) fun w => (w.1, { y.2 with clash := y.2.clash ∨ ∃ x ∈ f.loose, w.2 ∈ x.names })) := by
  unfold dealDeep
  refine congrArg (deep · f >>= _) (congrArg _ (funext fun o => ?_))
  cases o; · rfl
  refine congrArg (_ >>= ·) (funext fun o => ?_)
  cases o <;> rfl
theorem adds_end (n) (x : Proc p π) (M e links r γ v) : Links.Gains (dealEnd keys enc z ω n x M e links r γ v) :=
  .bind (.each fun _ => .hidden _) fun _ => .bind (.run ..) fun _ => .bind (.change fun _ => Links.Gains.refl _) fun _ => .pure _
theorem adds_rest (n) (x : Proc p π) (M e links) : Links.Gains (dealRest keys enc z ω n x M e links) :=
  .bind (Gains'.batch _).run fun _ => .elim _ (.pure _) fun _ => .bind (.idealG _) fun _ => .bind (.lift _) fun _ => adds_end ..
def kappas (g : Whole p π) (keys : ℕ → Party p → Key) (n : ℕ) (sid : Batch p π) (j l : Party p) : Digest := gPriv g (.kappa (keys n l) sid j l)
/-- The end of a dealing in game 4, as one signature. -/
theorem end_right (n) (x : Proc p π) (M e links r γ v) {Rel : α → _ → Prop} {A : PMF α}
    (h : ∀ l', (∀ y ∈ u.1.loose, y ∈ l') → let κ := kappas g keys n (x.job, M) x.party
      let hd : Head p π := ⟨wired g z x M links (keys n) κ (trim r ∘ gaps (x.job, M) x.party v), (header r (ω.of n) γ).sigma, γ⟩
      Coupled Rel 1 0 A ((Env.closed.law (service p.C True True z (.sign x.party (enc (.head (x.job, M) hd))) u.1.shadow.book)).map fun a =>
        (some ({ head := some hd, sigs := fun _ => a.1 }, κ x.party), ⟨after' ω n r (gaps (x.job, M) x.party v)
          (dealt x M e links (keys n) hd) { u.1.shadow with book := a.2 }, l', u.1.clash⟩, u.2))) :
    Coupled Rel 1 0 A (RR g (dealEnd keys enc z ω n x M e links r γ v) u) := by
  have calm (κ) : Calm (publish enc x M e links (keys n) κ (trim r ∘ gaps (x.job, M) x.party v) (fun _ => pure γ)
      fun γ => (header r (ω.of n) γ).sigma) := by
    rw [publish_eq]
    refine (Path.each' fun l => ?_).bind fun _ _ => ⟨trivial, fun _ _ => trivial⟩
    cases links l; trivial; exact ⟨trivial, fun _ _ => trivial⟩
  rw [dealEnd, RR_bind, RR_each (v := kappas g keys n (x.job, M) x.party) fun l => by
    rw [RR_hidden, host_flat (by trivial), PMF.pure_map]; rfl, PMF.pure_bind, RR_bind, ← (calm _).run (ω := ω), RR_trueRun, publish_eq,
    lawWith_seq, PMF.bind_bind]
  refine Coupled.of_right fun w hw => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := wiring_right keys _ _ _ _ _ _ w hw
  have := h _ h5
  rw [pure_bind, use, lawWith_call_seq, RR_use, PMF.bind_map, PMF.bind_bind, h1, h2, h3]
  simp only [comp, lawWith_pure, PMF.pure_bind, RR_bind, RR_modify, RR_pure, h4]
  exact this
theorem body_left {m : Mem p π} (ok : p.Ok) {n} {x : Proc p π} {M} (hM : p.f + 1 ≤ #{i | (M i).isSome}) (hj : M x.party = some n)
    (dr : ∀ l, drawn keys (x.job, M) x.party l = some (keys n l)) (e links v t) (hs : m.streams n = streamsOf (ω.of n) (x.job, M) x.party v) :
    lawWith (hostL g keys z m) (body enc keys n x M e links) t = lawWith (hostL g keys z m)
      (publish enc x M e links (keys n) (kappas g keys n (x.job, M) x.party) (trim (Batch.rows (x.job, M)) ∘ gaps (x.job, M) x.party v)
        (fun w => ask (.deal (x.job, M) x.party w)) fun γ => (header (Batch.rows (x.job, M)) (ω.of n) γ).sigma) t := by
  rw [body, lawWith_seq, each_det (v := kappas g keys n (x.job, M) x.party) fun l => by
    rw [ask, lawWith_call, hostL, serving, LL_map]
    simp only [look, dr, true_or, and_self]
    rw [LL_ite (by trivial), if_pos trivial, PMF.pure_map, PMF.pure_map]; rfl, PMF.pure_bind, lawWith_seq,
    each_det (v := fun l => trim (Batch.rows (x.job, M)) (streamsOf (ω.of n) (x.job, M) x.party v l)) fun l => by
      rw [lawWith_map, ask, lawWith_call, hostL, serving, LL_map]
      simp only [look, dr, true_or, and_self, if_true, hj, Option.getD_some, hs, LL_pure, PMF.pure_map], PMF.pure_bind, closing_eq ok hM]
end Gyre.Links.Shape
