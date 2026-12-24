import Common.Tools.Mean
import Rime.Proof.Identity.SessPlain
import Rime.Proof.Tools.PrimLaw
open Common.Hop
noncomputable section
namespace Rime.Sess.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {ℓ : Line} {W : World ℓ.n} {α β ι ι' τ : Type} (C' : PieceSet (setting ℓ W))
  (g : (y : (Signers W × Signed × Key) ⊕ Bytes ⊕ Own ℓ W) → τ → PMF (Both ℓ W y × τ))
abbrev Other (ℓ : Line) (W : World ℓ.n) := Option (Tok ℓ W × Option (Cont ℓ))
abbrev reseed (r : Key) (k : Tok ℓ W) : Tok ℓ W := { k with rnd := r }
def redo₀ : Other ℓ W → PMF (Other ℓ W)
  | some (k, none) => (unif Key).map fun r => some (reseed r k, none)
  | o => .pure o
def redo (s : Link ℓ W) : PMF (Link ℓ W) := (redo₀ s.other).map (⟨s.offer, ·⟩)
abbrev reset (r : Key) (o : Other ℓ W) : Other ℓ W := o.map fun y => (reseed r y.1, y.2)
def Like (s s' : Link ℓ W) : Prop := ∃ r, s' = ⟨s.offer, reset r s.other⟩
theorem like_refl (s : Link ℓ W) : Like s s := by
  obtain ⟨o, _ | ⟨k, c⟩⟩ := s
  exacts [⟨0, rfl⟩, ⟨k.rnd, rfl⟩]
theorem mean_val {Q : Type} {R : Q → Type} (h : (x : Q) → τ → PMF (R x × τ)) (μ : PMF ι) (F : ι → α → τ → ℝ≥0∞) (p : Prog Q R α) (t : τ) :
    mean μ (fun r => Hop.val h (F r) p t) = Hop.val h (fun a t => mean μ fun r => F r a t) p t := mean_comm ..
structure Late (μ : PMF ι) (Ψ Ψ' : β × Kept ℓ W → τ → ℝ≥0∞) (p' : M ℓ W (Both ℓ W) β) (p : ι → M ℓ W (Both ℓ W) β) : Prop where
  run : ∀ K t, mean μ (fun r => Hop.val g Ψ (p r K) t) = Hop.val g Ψ' (p' K) t
variable {g} {μ : PMF ι} {Ψ Ψ' : β × Kept ℓ W → τ → ℝ≥0∞}
theorem Late.pure {a' : β} {a : ι → β} (h : ∀ K t, mean μ (fun r => Ψ (a r, K) t) = Ψ' (a', K) t) :
    Late g μ Ψ Ψ' (Pure.pure a') fun r => Pure.pure (a r) := ⟨fun K t => by
  simp only [run_pure, Tool.Hyb.val_pure]; exact h K t⟩
theorem Late.bind {q' : M ℓ W (Both ℓ W) α} {f' : α → M ℓ W (Both ℓ W) β} {q : ι → M ℓ W (Both ℓ W) α}
    {f : ι → α → M ℓ W (Both ℓ W) β} (e : ∀ r, q r = q') (h : ∀ a, Late g μ Ψ Ψ' (f' a) fun r => f r a) :
    Late g μ Ψ Ψ' (q' >>= f') fun r => q r >>= f r := ⟨fun K t => by
  simp only [e, run_bind, Tool.Hyb.val_bind, mean_val]
  exact congrArg (Hop.val g · _ t) (funext₂ fun a t => (h a.1).run a.2 t)⟩
theorem Late.sure (a' : α) (a : ι → α) {f' : α → M ℓ W (Both ℓ W) β} {f : ι → α → M ℓ W (Both ℓ W) β}
    (h : Late g μ Ψ Ψ' (f' a') fun r => f r (a r)) : Late g μ Ψ Ψ' (Pure.pure a' >>= f') fun r => Pure.pure (a r) >>= f r := h
theorem Late.ite {c : Prop} {d : Decidable c} {p' q' : M ℓ W (Both ℓ W) β} {p q : ι → M ℓ W (Both ℓ W) β}
    (h : c → Late g μ Ψ Ψ' p' p) (h' : ¬ c → Late g μ Ψ Ψ' q' q) :
    Late g μ Ψ Ψ' (@_root_.ite _ c d p' q') fun r => @_root_.ite _ c d (p r) (q r) := by
  by_cases k : c
  · simp only [if_pos k]; exact h k
  · simp only [if_neg k]; exact h' k
theorem Late.map {p' : M ℓ W (Both ℓ W) β} {p : ι' → M ℓ W (Both ℓ W) β} {φ : ι → ι'} (h : Late g μ Ψ Ψ' p' fun r => p (φ r)) :
    Late g (μ.map φ) Ψ Ψ' p' p := ⟨fun K t => (mean_map μ φ _).trans (h.run K t)⟩
theorem Late.unmap {p' : M ℓ W (Both ℓ W) β} {p : ι' → M ℓ W (Both ℓ W) β} (φ : ι → ι') (h : Late g (μ.map φ) Ψ Ψ' p' p) :
    Late g μ Ψ Ψ' p' fun r => p (φ r) := ⟨fun K t => (mean_map μ φ _).symm.trans (h.run K t)⟩
theorem Late.one {p' : M ℓ W (Both ℓ W) β} {p : ι → M ℓ W (Both ℓ W) β} {a : ι} (h : Late g (.pure ()) Ψ Ψ' p' fun _ => p a) :
    Late g (.pure a) Ψ Ψ' p' p := ⟨fun K t => by have := h.run K t; rwa [mean_pure] at this ⊢⟩
theorem Late.sign {i ks msg r'} {f' : Option W.identity.Sig → M ℓ W (Both ℓ W) β} {f : Key → Option W.identity.Sig → M ℓ W (Both ℓ W) β}
    (h : ∀ r y, Late g (.pure ()) Ψ Ψ' (f' y) fun _ => f r y) :
    Late g (unif Key) Ψ Ψ' (up ((later ℓ W).sign i ks msg r') >>= f') fun r => up ((Sess.forger ℓ W).sign i ks msg r) >>= f r := ⟨fun K t => by
  have h (r y K t) : Hop.val g Ψ (f r y K) t = Hop.val g Ψ' (f' y K) t := by have := (h r y).run K t; rwa [mean_pure] at this
  simp only [run_bind, run_up, Tool.Hyb.val_bind, Tool.Hyb.val_map, h, later, Sess.forger]
  split
  · simp only [Tool.Hyb.val_bind, Tool.Hyb.val_sample]; rfl
  · exact mean_const ..⟩
theorem commitWith_reseed (m : Sim ℓ W (Both ℓ W)) (grp a o S mask) (c : Coins) (r : Key) :
    commitWith m C' grp a o S mask (c.1, c.2.1, r, c.2.2.2) = Option.map (reseed r) <$> commitWith m C' grp a o S mask c := by
  unfold commitWith
  dsimp only
  split
  · simp only [_root_.map_bind]
    refine congrArg _ (funext fun no => ?_)
    split <;> simp only [_root_.map_bind, map_pure, Option.map_some]
  · rfl
theorem mean_third {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (F : A × B × C × D → ℝ≥0∞) : mean (unif (A × B × C × D)) F =
      mean (unif (A × B × C × D)) fun c => mean (unif C) fun r => F (c.1, c.2.1, r, c.2.2.2) := by
  simp only [mean_unif_prod, mean_const]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => ?_))
  exact mean_comm (unif C) (unif D) fun c d => F (a, b, c, d)
theorem Late.commit {grp a o salt S} {f' : Option (Tok ℓ W) → M ℓ W (Both ℓ W) β} {f : ι → Option (Tok ℓ W) → M ℓ W (Both ℓ W) β}
    (h : ∀ k, Late g (μ.bind fun r => (unif Key).map (r, ·)) Ψ Ψ' (f' k) fun r => f r.1 (k.map (reseed r.2))) :
    Late g μ Ψ Ψ' (Sess.commit (later ℓ W) C' grp a o salt S >>= f') fun r => Sess.commit (Sess.forger ℓ W) C' grp a o salt S >>= f r := by
  simp only [commit_eq, LawfulMonad.bind_assoc]
  refine Late.bind (fun _ => rfl) fun tau => Late.bind (fun _ => rfl) fun mask => ⟨fun K t => ?_⟩
  have e (m : Sim ℓ W (Both ℓ W)) (hm : m.coins a.i tau = sample (unif Coins)) (f : Option (Tok ℓ W) → M ℓ W (Both ℓ W) β) (Ψ) :
      Hop.val g Ψ ((up (m.coins a.i tau) >>= fun c => commitWith m C' grp a o S mask c >>= f) K) t =
        mean (unif Coins) fun c => Hop.val g (fun k t => Hop.val g Ψ (f k.1 k.2) t) (commitWith m C' grp a o S mask c K) t := by
    simp only [hm, run_bind, run_up, Tool.Hyb.val_bind, Tool.Hyb.val_map, Tool.Hyb.val_sample]; rfl
  have e' (r) : Hop.val g Ψ ((up ((Sess.forger ℓ W).coins a.i tau) >>= fun c => commitWith (Sess.forger ℓ W) C' grp a o S mask c >>= f r) K) t =
      mean (unif Coins) fun c => Hop.val g (fun k t => mean (unif Key) fun x => Hop.val g Ψ (f r (k.1.map (reseed x)) k.2) t)
        (commitWith (later ℓ W) C' grp a o S mask c K) t := by
    refine (e (Sess.forger ℓ W) rfl (f r) Ψ).trans ((mean_third _).trans (congrArg _ (funext fun c => ?_)))
    simp only [commitWith_reseed, run_map, Tool.Hyb.val_map]
    exact mean_val ..
  rw [e (later ℓ W) rfl, funext e', mean_comm]
  refine congrArg _ (funext fun c => ?_)
  rw [mean_val]
  refine congrArg (Hop.val g · _ t) (funext₂ fun k t => Eq.trans ?_ ((h k.1).run k.2 t))
  simp only [mean_bind, mean_map]
abbrev Gave (x : Req ℓ W) := (Option x.Rep × Link ℓ W × List (Note (setting ℓ W))) × Bool
def After {x : Req ℓ W} (Ψ Ψ' : Gave x × Kept ℓ W → τ → ℝ≥0∞) : Prop := ∀ y n b K t l l', Like l l' →
  mean (redo l) (fun l => Ψ (((y, l, n), b), K) t) = Ψ' (((y, l', n), b), K) t
variable {x : Req ℓ W} {Φ Φ' : Gave x × Kept ℓ W → τ → ℝ≥0∞}
theorem After.kept (H : After Φ Φ') (o st r y n b) :
    Late g (redo₀ st) Φ Φ' (pure ((y, ⟨o, reset r st⟩, n), b)) fun ot => pure ((y, ⟨o, ot⟩, n), b) :=
  Late.pure fun K t => (mean_map (redo₀ st) (Link.mk o) _).symm.trans (H y n b K t ⟨o, st⟩ _ ⟨r, rfl⟩)
theorem After.done (H : After Φ Φ') (o : Option (Off ℓ)) (k : Tok ℓ W) (c : Cont ℓ) (r y n b) :
    Late g μ Φ Φ' (pure ((y, ⟨o, some (reseed r k, some c)⟩, n), b)) fun _ => pure ((y, ⟨o, some (k, some c)⟩, n), b) :=
  Late.pure fun K t => by
    have := H y n b K t ⟨o, some (k, some c)⟩ _ ⟨r, rfl⟩
    rw [redo, show redo₀ (some (k, some c)) = .pure (some (k, some c)) from rfl, PMF.pure_map, mean_pure] at this
    exact (mean_const ..).trans this
theorem After.gone (H : After Φ Φ') (o : Option (Off ℓ)) (y n b) :
    Late g μ Φ Φ' (pure ((y, ⟨o, none⟩, n), b)) fun _ => pure ((y, ⟨o, none⟩, n), b) := Late.pure fun K t => by
  rw [mean_const, ← H y n b K t ⟨o, none⟩ _ (like_refl _), redo, redo₀, PMF.pure_map, mean_pure]
  nofun
theorem step_late (grp a room) (x : Req ℓ W) {Φ Φ' : Gave x × Kept ℓ W → τ → ℝ≥0∞} (H : After Φ Φ') {s s'} (h : Like s s') :
    Late g (redo s) Φ Φ' (step (later ℓ W) C' grp a room x s') (step (Sess.forger ℓ W) C' grp a room x) := by
  obtain ⟨so, st⟩ := s
  obtain ⟨r', rfl⟩ := h
  refine Late.map ?_
  dsimp only
  cases x with
  | offer => exact Late.ite (fun _ => Late.bind (fun _ => rfl) fun o => H.kept ..) fun _ => H.kept ..
  | commit u salt S =>
    rcases so with _ | o
    · exact H.kept ..
    refine Late.ite (fun _ => Late.commit C' fun k => ?_) fun _ => H.kept ..
    rcases k with _ | k
    · refine Late.pure fun K t => ?_
      simp only [mean_bind, mean_map, mean_const]
      exact (mean_map (redo₀ st) (Link.mk none) _).symm.trans (H _ _ _ K t ⟨none, st⟩ _ ⟨r', rfl⟩)
    · refine Late.bind (fun _ => rfl) fun o' => Late.pure fun K t => ?_
      simp only [mean_bind, mean_map, mean_const]
      have := H (some (k.cm, k.sw, digests o.cell, o'.u)) [.offer, .commit] false K t ⟨o', some (k, none)⟩ _ (like_refl _)
      rwa [redo, redo₀, mean_map, mean_map] at this
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c⟩
    · exact Late.one (H.gone ..)
    · refine Late.map (Late.ite (fun _ => Late.ite (fun _ => Late.bind (fun _ => rfl) fun mu => Late.bind (fun _ => rfl) fun ct =>
        Late.ite (fun _ => Late.sign fun r y => ?_) fun _ => H.gone ..) fun _ => H.gone ..) fun _ =>
          (H.kept so (some (k, none)) r' none [] false).unmap _)
      rcases y with _ | y
      · exact H.gone ..
      exact Late.ite (fun _ => Late.sure (some (reseed r' k)) (fun _ => some (reseed r k))
          (Late.bind (fun _ => rfl) fun _ => H.done _ (reseed r k) _ r' ..))
        fun _ => Late.sure (some (reseed r' k)) (fun _ => some (reseed r k)) (Late.bind (fun _ => rfl) fun _ => H.done _ (reseed r k) _ r' ..)
    · exact Late.one (H.done ..)
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c⟩
    · exact Late.one (H.gone ..)
    · exact Late.map ((H.kept so (some (k, none)) r' none [] false).unmap _)
    · exact Late.one (Late.ite (fun _ => Late.bind (fun _ => rfl) fun o => Late.ite (fun _ => Late.bind (fun _ => rfl) fun _ =>
        Late.bind (fun _ => rfl) fun fl => Late.bind (fun _ => rfl) fun r => Late.ite
          (fun _ => Late.bind (fun _ => rfl) fun _ => H.gone ..) fun _ => H.gone ..) fun _ => H.gone ..) fun _ => H.done ..)
end Rime.Sess.Identity
