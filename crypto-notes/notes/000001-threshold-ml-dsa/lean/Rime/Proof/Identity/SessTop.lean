import Rime.Proof.Bound.RowSide
import Rime.Proof.Identity.SessLate
import Rime.Proof.Identity.SessSpec
import Rime.Proof.OpenSessions.RenewMain
open Common.Hop Rime.Bound
noncomputable section
namespace Rime.Sess.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open Rime.Sess.Renew Rime.Identity Rime.Identity.Many
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β τ : Type} (C' : PieceSet (setting ℓ W))
  (g : (y : (Signers W × Signed × Key) ⊕ Bytes ⊕ Own ℓ W) → τ → PMF (Both ℓ W y × τ))
  (l : α → State ℓ W → Right ℓ W β) (fin : β → τ → ℝ≥0∞)
def worth (m : Sim ℓ W (Both ℓ W)) (p : Prog (Dealt.Call (Sig ℓ W)) (Replies ℓ W) α) (s : State ℓ W) (t : τ) : ℝ≥0∞ :=
  Hop.val g fin (p.serve (answer m C') s >>= fun r => l r.1 r.2) t
theorem worth_draw (m) {γ : Type} (q : PMF γ) (k s t) :
    worth C' g l fin m (.draw q k) s t = mean q fun b => worth C' g l fin m (k b) s t := Tool.Hyb.val_draw ..
theorem worth_ask (m x k s t) : worth C' g l fin m (.ask x k) s t =
    Hop.val g (fun r t => worth C' g l fin m (k r.1) r.2 t) (answer m C' x s) t :=
  (congrArg (Hop.val g fin · t) (Law.bind_assoc (answer m C' x s) _ _)).trans (Tool.Hyb.val_bind' ..)
theorem deferred (hl : ∀ a s v, l a (put s v) = l a s) (p : Prog (Dealt.Call (Sig ℓ W)) (Replies ℓ W) α) :
    ∀ (s : State ℓ W) (L : List _) (u u' : Links ℓ W) t, L.Nodup → (∀ j ∉ L, (u j).other = none) → (∀ j, Like (u j) (u' j)) →
    mean (Renew.spread (fun _ => redo) L u) (fun v => worth C' g l fin (Sess.forger ℓ W) p (put s v) t) =
      worth C' g l fin (later ℓ W) p (put s u') t := by
  induction p with
  | ret a =>
    intro s L u u' t _ _ _
    have e (m v) : worth C' g l fin m (.ret a) (put s v) t = Hop.val g fin (l a s) t := congrArg (Hop.val g fin · t) (hl a s v)
    simp only [e, mean_const]
  | draw q k ih =>
    intro s L u u' t h1 h2 h3
    simp only [worth_draw]
    rw [mean_comm]
    exact congrArg _ (funext fun b => ih b s L u u' t h1 h2 h3)
  | ask x k ih =>
    intro s L u u' t h1 h2 h3
    simp only [worth_ask]
    by_cases hx : ∀ i l b y, x ≠ .request i l b y
    · have e : answer (later ℓ W) C' x = answer (Sess.forger ℓ W) C' x := by
        cases x with
        | request i l b y => exact (hx i l b y rfl).elim
        | _ => rfl
      simp only [e, answer_put C' _ x hx, Tool.Hyb.val_map, mean_val]
      exact congrArg (Hop.val g · _ t) (funext₂ fun r t => ih r.1 r.2 L u u' t h1 h2 h3)
    obtain ⟨i, j, free, y, rfl⟩ : ∃ i l b y, x = .request i l b y := by push Not at hx; exact hx
    rcases hg : s.group with _ | grp
    · simp only [answer_none C' _ (.inl hg), Tool.Hyb.val_pure]; exact ih _ s L u u' t h1 h2 h3
    rcases hE : s.shares i with _ | E
    · simp only [answer_none C' _ (.inr hE), Tool.Hyb.val_pure]; exact ih _ s L u u' t h1 h2 h3
    obtain ⟨L', n, h5, h6, h7⟩ := rest_of (β := Link ℓ W) (i, j) h1
    rw [h7 _ u fun n => by
      rw [redo, h2 _ n, redo₀, PMF.pure_map, ← h2 _ n]
      nofun]
    simp only [answer_some C' _ hg hE, Tool.Hyb.val_map, update_self, update_idem, mean_val]
    refine (step_late C' grp ⟨i, s.ks i, E⟩ (roomOf s grp free) y (fun r b c K t v v' hv => ?_) (h3 (i, j))).run s.kept t
    have := ih (r, b) (next s i (r, b, c, K)) ((i, j) :: L') (update u (i, j) v) (update u' (i, j) v') t
      (List.nodup_cons.2 ⟨n, h5⟩) (fun m hm => ?_) fun m => ?_
    · simpa only [spread_cons, spread_update _ n, update_self, update_idem] using this
    · have hm := List.mem_cons.not.1 hm
      rw [update_of_ne fun e => hm (.inl e)]
      exact h2 m (h6 m (fun e => hm (.inr e)) fun e => hm (.inl e))
    · by_cases e : m = (i, j)
      · subst e; simpa only [update_self] using hv
      · simpa only [update_of_ne e] using h3 m
theorem same_of_val {Q : Type} {R : Q → Type} {p p' : Prog Q R α}
    (h : ∀ (σ : Type) (g : (x : Q) → σ → PMF (R x × σ)) fin t, Hop.val g fin p t = Hop.val g fin p' t) : Quantum.Same p p' := fun σ g t => by
  have e (q : PMF (α × σ)) (r) : avg q (fun x => if (x.1, x.2) = r then 1 else 0) = q r := by
    unfold avg; beta_reduce
    rw [tsum_eq_single r fun x hx => by rw [if_neg hx, mul_zero], if_pos rfl, mul_one]
  exact PMF.ext fun r => (e _ r).symm.trans ((h σ g (fun a s => if (a, s) = r then 1 else 0) t).trans (e _ r))
theorem same_late (B : Player ℓ W) (vk) : Quantum.Same ((toForge C').run B vk) ((toLate C').run B vk) := by
  refine Quantum.Same.aside _ (.draw _ fun rho _ => .draw _ fun A _ => .draw _ fun ks _ => same_of_val fun σ g fin t => ?_)
  have := deferred C' g (toForge C').last fin (fun _ _ _ => rfl) (B (rho, A, fun i =>
      if h : Honest (G := setting ℓ W) i then vk ⟨i, h⟩ else (W.identity.gen (ks i)).1))
    (State.start rho A ks fun i => if h : Honest (G := setting ℓ W) i then vk ⟨i, h⟩ else (W.identity.gen (ks i)).1) []
    (fun _ => ⟨none, none⟩) (fun _ => ⟨none, none⟩) t List.nodup_nil (fun _ _ => rfl) fun _ => like_refl _
  rw [Renew.spread, mean_pure] at this
  exact this
theorem same_run {I Q I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (Λ : Layer I R α I' R' α') {A A' : I → Prog Q R α}
    (h : ∀ i, Quantum.Same (A i) (A' i)) (i : I') : Quantum.Same (Λ.run A i) (Λ.run A' i) :=
  .aside _ ((Quantum.Same.refl _).bind fun (y : I × Λ.σ) => ((h y.1).serve _ _).bind fun _ => .refl _)
theorem euf_same {L : Scheme} {B B' : Forger L} (h : ∀ vk, Quantum.Same (B vk) (B' vk)) : euf L B = euf L B' := by
  unfold euf
  rw [Tool.Hyb.odds_val, Tool.Hyb.odds_val]
  refine congrArg (fun m => (avg m _).toReal) (Quantum.Same.draw _ (fun x _ => ?_) _ _ _)
  exact ((h _).serve _ _).bind fun _ => .refl _
theorem hedged_same {L : Scheme} {B B' : (scheme L).Forger (Bytes × L.Sig)} (h : ∀ vk, Quantum.Same (B vk) (B' vk)) :
    hedged L B = hedged L B' := by
  unfold hedged Common.SigScheme.euf Common.Env.Pr Common.Env.law
  refine congrArg (fun m : _ → PMF _ => ((PMF.bind _ m) True).toReal) (funext fun s => congrArg _ ?_)
  exact (Quantum.Same.refl _).bind (fun k => ((h _).serve _ _).bind fun _ => .refl _) _ _ _
theorem hop (H : Standard) : Session.Hop := fun ℓ W C' B N δ d j hN δ0 up => by
  have s := same_run (toSigner W.identity j) (same_late C' B)
  rw [euf_same s, Session.forger, hedged_same (same_run (strip W.identity d) s)]
  exact H _ _ _ δ d ((plain_late C' hN).one j) δ0 up
theorem opened (H : Session.Hop) : Session.Opened := fun ℓ W C' x δ d weak B v N hN δ0 up => by
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  split
  · exact le_rfl
  · exact sum_le_sum fun j _ => H ℓ W C' B N δ d j hN δ0 up
theorem count_forge (x : Dealt.Call (Sig ℓ W)) (s : State ℓ W) :
    Law.Calls (onBelow fun _ => true) (answer (Sess.forger ℓ W) C' x s) (!isOra x).toNat := by
  by_cases h : isOra x
  · cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | cases h
  · rw [Bool.not_eq_true] at h; rw [h]
    refine Law.calls_mono (n := Sess.work ℓ * 0 + 1) ?_ (by simp)
    refine answer_calls (drawn_costs (fun _ _ => ?_) (fun _ => ?_) fun i _ _ _ => ?_) C' x (by simp [h]) s
    exacts [calls_call _ le_rfl, calls_call _ le_rfl, by split; exacts [calls_one _, trivial]]
theorem leads_signer (L : Scheme) {ι : Type} [Fintype ι] (i : ι) (j : ℕ) : ShapedAbove (toSigner L i) (fun _ => false) (fun _ => false)
    (fun _ => ()) (fun _ => True) (fun _ => 1) 0 1 j False := by
  refine ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩, ⟨fun _ _ _ => trivial, fun x s _ _ => ?_, fun _ _ _ => trivial⟩,
    signer_steps L i, fun _ _ => trivial, False.elim⟩
  simp only [toSigner]; split
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
theorem made_strip (L : Scheme) (d : L.Sig) (j : ℕ) : Shaped (strip L d) (fun _ => false) (fun _ => false) (fun _ => ())
    (fun _ => True) (fun _ => 1) 0 j False :=
  ⟨fun _ _ => .ret none, fun _ => True, ⟨nofun, nofun⟩,
    ⟨fun _ => trivial, fun _ _ _ _ => ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩, fun _ _ => trivial, False.elim⟩
theorem count_forger (j d) {B : Player ℓ W} {N : ℕ} (h : Sends isOra B N) (y) :
    Law.Calls (fun _ => true) (Session.forger C' j d B y) N := by
  have a := calls_run (toForge C') (c' := fun _ => true) (fun _ _ _ _ _ _ _ => trivial) (count_forge C') (fun _ _ => trivial) h
  have b := calls_run (toSigner W.identity j) (c := fun _ => true) (c' := fun _ => true) (fun _ _ _ => trivial) (fun c t => by
    simp only [toSigner]; split
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]) (fun _ _ => trivial) a
  exact calls_run (strip W.identity d) (c := fun _ => true) (fun _ => trivial) (fun _ _ => ⟨le_rfl, fun _ => trivial⟩) (fun _ _ => trivial) b y
theorem row (tl : Tools) (ls : Lasts) : Session.Row := fun ℓ W C' ld r j d h => by
  have k' : 1 ≤ Keygen.width (setting ℓ W) := one_le_two.trans (two_le_width _)
  refine ⟨((Shaped.comp' tl ls k' (leads_dealt tl h r False) (.comp' tl ls k' (leads_forge C' _)
    (.comp' tl ls k' (leads_signer W.identity j _) (made_strip W.identity d _)))).mono
    (le_of_eq ?_) fun _ d => d.1).solver' tl ls (fun A => ?_) ?_ False.elim False.elim, fun A N s y => ?_⟩
  · simp [atop]
  · simp only [tl.composes _ _ _ _ _ _ _ _ _ _ _ _, Session.forger]
  · omega
  · have z := (leads_dealt tl h r False).sends tl s
    rw [one_mul] at z
    beta_reduce
    generalize (Keygen.toDealt (Open.signer ℓ W) C' ld r).run A = B at z ⊢
    exact count_forger C' j d z y
theorem claims_of (H : Standard) (tl : Tools) (ls : Lasts) : Session.Claims := ⟨hop H, opened (hop H), row tl ls⟩
end Rime.Sess.Identity
