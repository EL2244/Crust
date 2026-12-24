import Rime.Witness.Controls.SeizeAll
import Rime.Witness.Controls.TightStatement
import Rime.Witness.Controls.TightSteps
/-! # The run of the adversary with two honest parties -/
open Rime.Model Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Rime.Witness.Controls.Tight
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Control (sure_keyId sure_piece sure_view)
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n} {g : (z : Ora (signer ρ W)) → z.Ans} {β : Type}
theorem wp_at {x seed vk p i a r o Q} {m : ℕ} {runs : List (Fin ρ.n × Option (Run (setting ρ W)))} {f : Option (Model.Message ρ W) → Play ρ W β}
    (here : runs[m]? = some (i, some a))
    (e : Live.val g (Model.round x p (seed i) i a r) = some o) (h : Wp g x (f (some o.1)) (st seed vk (some p) (runs.set m (i, o.2))) Q) :
    Wp g x (go (.deliver m r) >>= f) (st seed vk (some p) runs) Q := wp_go fun _ _ c => by
  simp only [Model.answer, here] at c
  obtain ⟨u, c₁, c₂⟩ := path_bind_iff.1 c
  rw [path_sure (Key.sure_round p _ i x a r) c₁, show ev g _ = some o from e] at c₂
  cases c₂; exact h
theorem wp_start {x seed vk p i runs Q} {f : Option (Model.Message ρ W) → Play ρ W β} (hi : i ∉ W.C) (hl : dealtBy (G := setting ρ W) i = [])
    (h : ∀ run rs nonce, Wp g x (f (some (.one (firstAt g p i nonce rs))))
      (st seed vk (some p) (runs ++ [(i, some (.one run rs (firstAt g p i nonce rs)))])) Q) :
    Wp g x (go (.start i) >>= f) (st seed vk (some p) runs) Q := wp_go fun _ _ c => by
  simp only [Model.answer, if_pos hi] at c
  obtain ⟨o, c₁, c₂⟩ := path_bind_iff.1 c
  obtain ⟨run, rs, nonce, rfl⟩ := path_round1 g p _ hl c₁
  cases c₂; exact h run rs nonce
def towardAt (g : (z : Ora (signer ρ W)) → z.Ans) (k : Fin ρ.n) (ek : W.kem.EK) (vw₂ sid : Dig) (j : Fin ρ.n) : Parcel (setting ρ W) × Dig × Dig :=
  let e := W.kem.enc ek 0; let ps : Dig := g (.h (.pair e.2 vw₂ (number (G := setting ρ W) j) (number (G := setting ρ W) k) e.1))
  let y := hide (zeros (W := W) j k) (g (.h (.pad ps)))
  ((e.1, y), g (.h (.tag ps y)), idAt g (g (.h (.pairKey (g (.h (.give ps)))))) sid k j)
def imagesAt (g : (z : Ora (signer ρ W)) → z.Ans) (vw₂ : Dig) (im : PieceSet (setting ρ W) → Vec 6 Fq) (j : Fin ρ.n) : Option (Dig × List Wide) :=
  if dealtBy (G := setting ρ W) j = [] then none else some (Prod.fst (g (.h (.image vw₂ j 0))),
    List.zipWith Wide.xor ((dealtBy j).map fun C => Wide.of (im C)) (List.ofFn (Prod.snd (g (.h (.image vw₂ j 0))))))
theorem final_passes {k : Counts} {least weak n seed vk runs} {p : Description (setting ρ W)} {r : RecoveryData (setting ρ W)}
    (hw : Within k least (st seed vk (some p) runs)) (hn : n ≤ k.qH) (h₀ : ∑ C, r.publicValues.img C = 0)
    (h₁ : ∀ j, Rime.Listed j (r.publicValues.ids j).2.1 (r.publicValues.ids j).2.2 ∧ (r.certifications j).1.1.length = 32 * secretLength j)
    (h₂ : ∀ j, W.identity.verify (p.keys j) (context "certify") (B.bytes (g (.h (.certify
      (g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues)))))) (number j) (r.certifications j).1)))) (r.certifications j).2) {b}
    (c : Lifted.OneH.Live.Path g (final k least weak (⟨r, [], [], epsilon fun z => Strong.sigDecode z = some ⟨take 48 (g (.f
      (muAt g ⟨r.publicValues.rho, g (.a r.publicValues.rho), 0⟩ (format [] []) ++ w1Encode 0))), 0, fun _ => false⟩⟩, n)
      (st seed vk (some p) runs)) b) : b = true := by
  obtain ⟨o, c₁, c₂⟩ := path_bind_iff.1 c
  have e : Live.val g (check p r) = some ⟨g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))), r.publicValues.rho,
      g (.a r.publicValues.rho), r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩ := by
    simp only [check, val_bind, val_test, val_H, val_all, val_expand, val_pure, Option.bind_some]
    exact step h₁ (step (fun j _ => if_pos (h₂ j)) rfl)
  rw [path_sure (Control.sure_check ..) c₁, show ev g _ = some _ from e] at c₂
  obtain ⟨y, c₃, c₄⟩ := path_bind_iff.1 c₂
  have pk : Group.pk (G := setting ρ W) ⟨g (.h (.group (g (.h (.description p))) r.view (g (.h (.publicValues r.publicValues))))), r.publicValues.rho,
      g (.a r.publicValues.rho), r.publicValues.img, fun j => (r.publicValues.ids j).2.2⟩ = ⟨r.publicValues.rho, g (.a r.publicValues.rho), 0⟩ := by
    simp only [Group.pk, Group.key, h₀, high_zero]
  rw [pk] at c₃
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (ev_point (g := g) r.publicValues.rho (g (.a r.publicValues.rho)) (format [] []))
  rw [path_sure (nd_point ..) c₃, hz] at c₄
  refine (Eq.symm c₄).trans (decide_eq_true ⟨Nat.zero_lt_succ _, ⟨z, rfl, ?_⟩, hw, hn⟩)
  split <;> simp [under, Released]
def Ends (g : (z : Ora (signer ρ W)) → z.Ans) (u : Fin ρ.n) (k : Counts) (least : Prop) (weak : Bool) :
    Except Bool (Output ρ W) → Model.State ρ W → Prop
  | .ok f, s => ∀ n ≤ k.qH, ∀ b, Lifted.OneH.Live.Path g (final k least weak (f, n) s) b → b = true
  | .error b, s => b = true ∧ (s.vk u = s.vk W.h ∨ ¬ Passes W ∧ ∃ sid, Live.val g (every u sid) = none)
theorem share_eq {E E' : PieceSet (setting ρ W) → Pair} {i} (S : SignerSet (setting ρ W)) (h : ∀ C, i ∉ C.1 → E C = E' C) :
    shareOf E i S = shareOf E' i S := sum_congr rfl fun C _ => by
  by_cases m : i ∈ C.1
  · simp [m]
  · rw [h C m]
attribute [local irreducible] Sure in
theorem sure_every (u sid) : Sure (every (W := W) u sid) := by
  unfold every
  exact Sure.bind (Sure.mapM _ fun _ => sure_piece ..) fun _ => Sure.bind (Sure.test _) fun _ => Sure.pure _
theorem val_every {u sid} (N : PieceSet (setting ρ W) → Fin 64 × Pair) (h : ∀ C, Live.val g (piece 0 sid C) = some (N C)) :
    Live.val g (every u sid) = if ∀ i, i = u ∨ i = W.h → ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
      (setting ρ W).check i S.1 (shareOf (fun C => (N C).2) i S) then some fun C => (N C).2 else none := by
  have e : (fun C => (((pieceSets (setting ρ W)).map N)[(pieceSets _).idxOf C]?.map (·.2)).getD 0) = fun C => (N C).2 :=
    funext fun C => by rw [map_idx (mem_parts C)]; rfl
  rw [every, val_bind, val_mapM g _ _ N fun C _ => h C, Option.bind_some]
  refine (congrArg (fun E : PieceSet (setting ρ W) → Pair => Live.val g (test (∀ i, i = u ∨ i = W.h → ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
    (setting ρ W).check i S.1 (shareOf E i S)) >>= fun _ => pure E)) e).trans ?_
  generalize (fun C => (N C).2) = E
  unfold test
  split <;> rfl
theorem mapM_some {ι γ : Type} {f : ι → Y (signer ρ W) γ} : ∀ {l : List ι} {r}, Live.val g (l.mapM f) = some r → ∀ a ∈ l, ∃ b, Live.val g (f a) = some b
  | [], _, _ => nofun
  | a :: l, _, h => by
    rw [List.mapM_cons, val_bind] at h
    obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 h
    rw [val_bind] at h
    obtain ⟨r, e', -⟩ := Option.bind_eq_some_iff.1 h
    exact List.forall_mem_cons.2 ⟨⟨b, e⟩, mapM_some e'⟩
theorem every_inv {u sid E} (h : Live.val g (every u sid) = some E) : ∃ N : PieceSet (setting ρ W) → Fin 64 × Pair,
    (∀ C, Live.val g (piece 0 sid C) = some (N C)) ∧ E = (fun C => (N C).2) ∧ ∀ i, i = u ∨ i = W.h → ∀ S : SignerSet (setting ρ W), i ∈ S.1 →
      (setting ρ W).check i S.1 (shareOf (fun C => (N C).2) i S) := by
  have h' := h
  rw [every, val_bind] at h'
  obtain ⟨r, e, -⟩ := Option.bind_eq_some_iff.1 h'
  choose N hN using fun C => mapM_some e C (mem_parts C)
  rw [val_every N hN] at h
  split at h <;> cases h
  exact ⟨N, hN, rfl, ‹_›⟩
theorem every_some (ps : Passes W) (lt : ρ.t < ρ.n) (u sid) : Live.val g (every u sid) ≠ none := by
  obtain ⟨draw, d₁, d₂⟩ := ps
  rw [val_every (fun C => (0, draw (g (.h (.pieceKey 0 sid C))) (g (.h (.piece sid C 0))))) fun C => ?_,
    if_pos fun i _ S m => d₂ _ i S m fun C _ => ⟨_, _, rfl⟩]
  · nofun
  rw [piece, List.finRange_succ]
  simp only [pieceTries, val_bind, val_H, Option.bind_some, val_need]
  refine (congrArg (Option.bind · _) (d₁ (g (.h (.pieceKey 0 sid C))) (g (.h (.piece sid C 0))))).trans ?_
  rw [Option.bind_some, if_pos (.inl lt)]; rfl
theorem id_symm (K sid) (i j : Party (setting ρ W)) : idAt g K sid i j = idAt g K sid j i := by
  rw [idAt, idAt, pairNumber, pairNumber, min_comm, max_comm]
attribute [local irreducible] Sure in
theorem walk (w : WorksIn g) (t : 1 ≤ ρ.t) (n : ρ.n = ρ.t + 2) {u : Fin ρ.n} (hu : u.val = ρ.t) (hh' : W.h.val = ρ.t + 1)
    (hC : W.C = Iio u) (D : PieceSet (setting ρ W)) (uD : u ∈ D.1) (hD : W.h ∈ D.1) {k : Counts} (hN : 2 ≤ k.qRun) (hR : 1 ≤ k.qG) (least weak em)
    (seed) (vk : Keys ρ W) (hv : ∀ j, vk j = if j ∉ W.C then some (W.identity.gen (g (.h (.identity (seed j))))).1 else none) :
    Wp g ⟨false, em⟩ (taken u D vk) (st seed vk none []) (Ends g u k least weak) := by
  have uh : u < W.h := by rw [Fin.lt_def]; omega
  have tri (j : Fin ρ.n) : j < u ∨ j = u ∨ j = W.h := by have := j.2; rw [Fin.lt_def, Fin.ext_iff, Fin.ext_iff]; omega
  have up {γ : Type} (f : Fin ρ.n → γ) (a b : γ) : update (update f u a) W.h b u = a ∧ update (update f u a) W.h b W.h = b ∧
      ∀ j < u, update (update f u a) W.h b j = f j :=
    ⟨by rw [update_of_ne uh.ne, update_self], update_self .., fun j l => by rw [update_of_ne (l.trans uh).ne, update_of_ne l.ne]⟩
  have gu : u ∉ W.C := by simp [hC]
  have gh : W.h ∉ W.C := by simpa [hC] using uh.le
  have lu : dealtBy (G := setting ρ W) u = [] := led_none t hu.ge
  have lh : dealtBy (G := setting ρ W) W.h = [] := led_none t (by omega)
  have sp : Spare vk (epsilon (Spare vk)) := epsilon_spec (w.spare vk)
  have κu : vk u = some (W.identity.gen (g (.h (.identity (seed u))))).1 := by rw [hv, if_pos gu]
  have κh : vk W.h = some (W.identity.gen (g (.h (.identity (seed W.h))))).1 := by rw [hv, if_pos gh]
  unfold taken
  generalize epsilon (Spare vk) = y at sp
  simp only [κu, κh]
  split
  · next e => exact wp_throw ⟨rfl, .inl (κu.trans (e ▸ κh.symm))⟩
  rename_i apart
  generalize hp : (⟨[], update (update (fun j => (W.identity.gen (y j)).1) u (W.identity.gen (g (.h (.identity (seed u))))).1) W.h
    (W.identity.gen (g (.h (.identity (seed W.h))))).1⟩ : Description (setting ρ W)) = p
  obtain ⟨p₁, p₂, p₃⟩ : p.keys u = (W.identity.gen (g (.h (.identity (seed u))))).1 ∧ p.keys W.h = (W.identity.gen (g (.h (.identity (seed W.h))))).1 ∧
      ∀ j < u, p.keys j = (W.identity.gen (y j)).1 := by rw [← hp]; exact up ..
  have named : (none : Option (Description (setting ρ W))) = none ∧ p.name.length < 256 ∧ Injective p.keys ∧ ∀ j ∉ W.C, vk j = some (p.keys j) := by
    have own (j) (l : ¬ j < u) : vk j = some (p.keys j) := by
      obtain a | rfl | rfl := tri j
      exacts [absurd a l, p₁ ▸ κu, p₂ ▸ κh]
    refine ⟨rfl, by rw [← hp]; exact Nat.zero_lt_succ _, fun i j e => ?_, fun j hj => own j (by simpa [hC] using hj)⟩
    by_cases a : i < u <;> by_cases b : j < u
    · rw [p₃ i a, p₃ j b] at e; exact sp.1 e
    · exact (sp.2 i j (by rw [own j b, ← e, p₃ i a])).elim
    · exact (sp.2 j i (by rw [own i a, e, p₃ j b])).elim
    · obtain a' | rfl | rfl := tri i <;> obtain b' | e' | e' := tri j <;>
        first | exact absurd ‹_› a | exact absurd ‹_› b | exact e'.symm | exact (apart (by rw [← p₁, ← p₂]; subst e'; first | exact e | exact e.symm)).elim
  refine wp_go fun _ s' c => ?_
  obtain rfl : s' = st seed vk (some p) [] := (congrArg Prod.snd (show (_, _) = _ from c)).symm.trans (if_pos named)
  clear c
  refine wp_start gu lu fun run rs nonce => wp_start gh lh fun run' rs' nonce' => wp_run _ (Sure.H _) rfl ?_
  let a₁ (j : Fin ρ.n) : FirstEntry := ⟨0, g (.h (.coin (g (.h (.description p))) j 0)),
    (above (G := setting ρ W) j).map fun k => g (.h (.dealDigest (g (.h (.description p))) j k (zeros (W := W) j k)))⟩
  refine wp_run a₁ (by repeat' first | exact Sure.H _ | exact Sure.pure _ | exact Sure.need _ | apply sure_each | apply Sure.bind | apply Sure.mapM | intro _)
    (val_each g _ _ _ fun j => by
      simp only [val_bind, val_H, Option.bind_some]; rw [val_mapM g _ _ _ fun _ _ => rfl]; rfl) ?_
  obtain ⟨e₁₁, e₁₂, e₁₃⟩ := up a₁ (firstAt g p u nonce rs) (firstAt g p W.h nonce' rs')
  generalize update (update a₁ u (firstAt g p u nonce rs)) W.h (firstAt g p W.h nonce' rs') = e₁ at e₁₁ e₁₂ e₁₃ ⊢
  have deal (j k : Party (setting ρ W)) (h : j < k) : (e₁ j).deal j k = some (g (.h (.dealDigest (g (.h (.description p))) j k (zeros (W := W) j k)))) := by
    obtain a | rfl | rfl := tri j
    · rw [e₁₃ j a]; exact map_idx (mem_above.2 h) _
    · rw [e₁₁, zeros, sent_none lu]; exact map_idx (mem_above.2 h) _
    · rw [e₁₂, zeros, sent_none lh]; exact map_idx (mem_above.2 h) _
  have len₁ (j : Party (setting ρ W)) : (e₁ j).deals.length = (above j).length := by
    obtain a | rfl | rfl := tri j
    exacts [e₁₃ j a ▸ List.length_map _, e₁₁ ▸ List.length_map _, e₁₂ ▸ List.length_map _]
  have void (j) (k) (hk : k ∈ above j) (z : Rime.sent (G := setting ρ W) j k = []) :
      (e₁ j).deal j k = some (g (.h (.dealDigest (g (.h (.description p))) j k []))) := by rw [deal j k (mem_above.1 hk), zeros, z]; rfl
  obtain ⟨s₂, v₂, e⟩ := val_one g ⟨false, em⟩ p (seed u) w run rs _ e₁ e₁₁ len₁ void
  obtain ⟨s₂', v₂', e'⟩ := val_one g ⟨false, em⟩ p (seed W.h) w run' rs' _ e₁ e₁₂ len₁ void
  refine wp_at rfl e (wp_at rfl e' ?_)
  clear e e'
  refine wp_run _ (sure_view ..) (val_viewAt ..) ?_
  generalize viewAt g (g (.h (.description p))) 1 (fun j => .one (e₁ j)) = vw₁ at v₂ v₂' ⊢
  generalize hd : g (.h (.draw run vw₁ .kem)) = dk at v₂ ⊢
  generalize hd' : g (.h (.draw run' vw₁ .kem)) = dk' at v₂' ⊢
  let m : SecondEntry (setting ρ W) := ⟨(W.kem.gen dk).1, 0⟩
  let a₂ (j : Fin ρ.n) : SecondEntry (setting ρ W) × W.identity.Sig :=
    (m, sigAt w y j "round" (g (.h (.round vw₁ 2 (number (G := setting ρ W) j) (g (.h (.entry (.two m))))))))
  refine wp_run a₂ (by repeat' first | exact Sure.H _ | exact Sure.pure _ | exact Sure.need _ | apply sure_each | apply Sure.bind | apply Sure.mapM | intro _) (val_each g _ _ _ fun j => by
    simp only [val_bind, val_H, Option.bind_some, val_pure]; rw [val_signed w (said_round ..)]; rfl) ?_
  obtain ⟨e₂₁, e₂₂, e₂₃⟩ := up a₂ ((⟨(W.kem.gen dk).1, g (.h (.dealDraw rs .coin))⟩ : SecondEntry (setting ρ W)), s₂)
    ((⟨(W.kem.gen dk').1, g (.h (.dealDraw rs' .coin))⟩ : SecondEntry (setting ρ W)), s₂')
  generalize update (update a₂ u ((⟨(W.kem.gen dk).1, g (.h (.dealDraw rs .coin))⟩ : SecondEntry (setting ρ W)), s₂)) W.h
    ((⟨(W.kem.gen dk').1, g (.h (.dealDraw rs' .coin))⟩ : SecondEntry (setting ρ W)), s₂') = e₂ at e₂₁ e₂₂ e₂₃ ⊢
  have q₁ (j : Party (setting ρ W)) : W.identity.verify (p.keys j) (context "round")
      (B.bytes (g (.h (.round vw₁ 2 (number j) (g (.h (.entry (.two (e₂ j).1)))))))) (e₂ j).2 := by
    obtain a | rfl | rfl := tri j
    · rw [e₂₃ j a, p₃ j a]; exact verify_sig w (said_round ..)
    · rw [e₂₁, p₁]; exact v₂
    · rw [e₂₂, p₂]; exact v₂'
  have q₂ (j) : W.kem.valid (e₂ j).1.ek := by
    obtain a | rfl | rfl := tri j
    exacts [e₂₃ j a ▸ w.valid _, e₂₁ ▸ w.valid _, e₂₂ ▸ w.valid _]
  have q₃ (j) : g (.h (.coin (g (.h (.description p))) j (e₂ j).1.coin)) = (e₁ j).coin := by
    obtain a | rfl | rfl := tri j
    · rw [e₂₃ j a, e₁₃ j a]
    · rw [e₂₁, e₁₁]; rfl
    · rw [e₂₂, e₁₂]; rfl
  refine wp_at rfl (val_two g p (seed u) lu em run rs vw₁ e₁ _ e₂ e₂₁ q₁ q₂ q₃) (wp_at rfl (val_two g p (seed W.h) lh em run' rs' vw₁ e₁ _ e₂ e₂₂ q₁ q₂ q₃) ?_)
  refine wp_run _ (sure_view ..) (val_viewAt ..) (wp_run _ (Sure.H _) rfl (wp_run _ (Sure.expand _) rfl ?_))
  generalize viewAt g vw₁ 2 (fun j => .two (e₂ j).1) = vw₂
  generalize (g (.h (.rho vw₁ fun j => (e₂ j).1.coin)) : Key × Dig) = r
  obtain ⟨rho, sid⟩ := r
  refine wp_own fun o c => ?_
  obtain rfl : o = Live.val g (every u sid) := path_sure (by have := sure_every (W := W) u sid; unfold Sure at this; exact this) c
  cases hE : Live.val g (every u sid) with
  | none => exact ⟨rfl, .inr ⟨fun ps => every_some ps (by omega) u sid hE, sid, hE⟩⟩
  | some E =>
  obtain ⟨N, drawn, rfl, ok⟩ := every_inv hE
  have fine (i) (hi : i = u ∨ i = W.h) (E : PieceSet (setting ρ W) → Pair) (h : ∀ C, i ∉ C.1 → E C = (N C).2) (S : SignerSet (setting ρ W)) (m : i ∈ S.1) :
      (setting ρ W).check i S.1 (shareOf E i S) := by rw [share_eq S h]; exact ok i hi S m
  have st' (k ek j) : Sure (toward (W := W) k ek vw₂ sid j) := by unfold Sure; exact fun _ _ _ _ _ _ => trivial
  refine wp_run (towardAt g u (W.kem.gen dk).1 vw₂ sid) (sure_each _ _ fun j => st' ..) (val_each g _ _ _ fun j => rfl)
    (wp_run (towardAt g W.h (W.kem.gen dk').1 vw₂ sid) (sure_each _ _ fun j => st' ..) (val_each g _ _ _ fun j => rfl) ?_)
  dsimp only
  generalize him : (fun C : PieceSet (setting ρ W) => if C = D then -∑ C' ∈ univ.erase D, Common.image (g (.a rho)) (N C').2
    else Common.image (g (.a rho)) (N C).2) = im
  refine wp_run (imagesAt g vw₂ im) (sure_each _ _ fun j => by unfold Sure; exact fun _ => trivial) (val_each g _ _ _ fun j => rfl) ?_
  let x := towardAt g u (W.kem.gen dk).1 vw₂ sid
  let x' := towardAt g W.h (W.kem.gen dk').1 vw₂ sid
  let a₃ (j : Fin ρ.n) : ThirdEntry (setting ρ W) := ⟨(above (G := setting ρ W) j).map fun k => (if k = u then (x j).2 else (x' j).2).1, 0,
    (above (G := setting ρ W) j).map fun k => (if k = u then (x j).2 else (x' j).2).2, none, imagesAt g vw₂ im j⟩
  obtain ⟨e₃₁, e₃₂, e₃₃⟩ := up a₃ (thirdAt g u run rs vw₂ sid e₂) (thirdAt g W.h run' rs' vw₂ sid e₂)
  generalize update (update a₃ u (thirdAt g u run rs vw₂ sid e₂)) W.h (thirdAt g W.h run' rs' vw₂ sid e₂) = e₃ at e₃₁ e₃₂ e₃₃ ⊢
  have img (j : Party (setting ρ W)) : (e₃ j).images = imagesAt g vw₂ im j := by
    obtain a | rfl | rfl := tri j
    · rw [e₃₃ j a]
    · rw [e₃₁, imagesAt, if_pos lu]; rfl
    · rw [e₃₂, imagesAt, if_pos lh]; rfl
  have listed (j : Party (setting ρ W)) : (e₃ j).tags.length = (above j).length ∧ Rime.Listed j (e₃ j).pairIds (e₃ j).sessionKey ∧
      (e₃ j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
    refine and_assoc.1 ⟨?_, by rw [img, imagesAt]; split <;> simp⟩
    obtain a | rfl | rfl := tri j
    · rw [e₃₃ j a]; simp [a₃, Rime.Listed]
    · rw [e₃₁]; simp [thirdAt, Rime.Listed]
    · rw [e₃₂]; simp [thirdAt, Rime.Listed]
  have zl (j k) : (zeros (W := W) j k).length ≤ (setting ρ W).width := by rw [zeros, List.length_replicate]; exact sent_le ..
  let link (k : Fin ρ.n) (dk : Dig) (j : Fin ρ.n) : Dig := g (.h (.pair (W.kem.enc (W.kem.gen dk).1 0).2 vw₂ (number (G := setting ρ W) j)
    (number (G := setting ρ W) k) (W.kem.enc (W.kem.gen dk).1 0).1))
  obtain ⟨give, got, hg, gz, e⟩ := val_three g p (seed u) lu ⟨false, em⟩ run rs vw₁ vw₂ e₁ rho sid (upperAt g u run vw₂ e₂) _ e₃
    (fun j => (x j).1) (link u dk) e₃₁ listed fun j hj => ⟨(hide_length (zl j u) _).trans List.length_replicate,
      by rw [hd]; exact congrArg (fun key => g (.h (.pair key vw₂ _ _ _))) (w.zero hd),
      by rw [e₃₃ j hj]; exact (map_idx (mem_above.2 hj) _).trans (by rw [if_pos rfl]; rfl), hide_hide (zl j u) _, deal j u hj⟩
  have par : update (fun j => (x' j).1) u (((above (G := setting ρ W) u).map fun k => (outAt g u run vw₂ e₂ k).1)[(above (G := setting ρ W) u).idxOf W.h]?.getD (x' u).1) =
      update (fun j => (x' j).1) u (outAt g u run vw₂ e₂ W.h).1 := by rw [map_idx (mem_above.2 uh)]; rfl
  obtain ⟨pc, hpc, pc₁, pc₂⟩ : ∃ pc : Party (setting ρ W) → Parcel (setting ρ W), pc = update (fun j => (x' j).1) u (outAt g u run vw₂ e₂ W.h).1 ∧
      pc u = (outAt g u run vw₂ e₂ W.h).1 ∧ ∀ j < u, pc j = (x' j).1 := ⟨_, rfl, update_self .., fun j a => update_of_ne a.ne ..⟩
  obtain ⟨lk, lk₁, lk₂⟩ : ∃ lk : Party (setting ρ W) → Dig, lk u = psAt g u run vw₂ e₂ W.h ∧ ∀ j < u, lk j = link W.h dk' j :=
    ⟨update (link W.h dk') u _, update_self .., fun j a => update_of_ne a.ne ..⟩
  obtain ⟨give', got', hg', gz', e'⟩ := val_three g p (seed W.h) lh ⟨false, em⟩ run' rs' vw₁ vw₂ e₁ rho sid (upperAt g W.h run' vw₂ e₂) _ e₃
    pc lk e₃₂ listed fun j hj => by
      obtain a | rfl | rfl := tri j
      · rw [pc₂ j a, lk₂ j a]
        exact ⟨(hide_length (zl j _) _).trans List.length_replicate,
          by rw [hd']; exact congrArg (fun key => g (.h (.pair key vw₂ _ _ _))) (w.zero hd'),
          by rw [e₃₃ j a]; exact (map_idx (mem_above.2 hj) _).trans (by rw [if_neg uh.ne']; rfl), hide_hide (zl j _) _, deal j _ hj⟩
      · rw [pc₁, lk₁]
        refine ⟨by rw [sent_none lu]; rfl, ?_, by rw [e₃₁]; exact map_idx (mem_above.2 hj) _, by rw [zeros, sent_none lu]; rfl, deal _ _ hj⟩
        rw [hd', psAt, outAt, encAt, e₂₂]; exact congrArg (fun key => g (.h (.pair key vw₂ _ _ _))) (w.opens dk' _ (.inr ⟨_, _, hd'⟩) (.inr (.inr ⟨_, _, _, _, rfl⟩)))
      · exact absurd hj (lt_irrefl _)
  rw [hpc, ← par] at e'
  refine wp_at rfl e (wp_at rfl e' ?_)
  clear e e'
  have kept (i) (hi : i ∈ D.1) (C : PieceSet (setting ρ W)) (c : i ∉ C.1) : Common.image (g (.a rho)) (N C).2 = im C := by
    rw [← him]; exact (if_neg fun e : C = D => c (e ▸ hi)).symm
  obtain ⟨b, s₄, len, v₄, e⟩ := val_four g p (seed u) w ⟨t, by omega⟩ lu em run rs vw₂ _ rho sid e₃ give got im N img (by rw [e₃₁]; rfl)
    (fun j ne => by
      obtain a | rfl | rfl := tri j
      · rw [min_eq_right a.le, max_eq_left a.le, e₃₃ j a, hg, if_pos a]
        exact (map_idx (mem_above.2 a) _).trans (by rw [if_pos rfl]; rfl)
      · exact absurd rfl ne
      · rw [min_eq_left uh.le, max_eq_right uh.le, e₃₁, hg, if_neg uh.not_gt, upperAt, map_idx (mem_above.2 uh)]
        exact map_idx (mem_above.2 uh) _) gz drawn (kept u uD) (fine u (.inl rfl))
  obtain ⟨b', s₄', len', v₄', e'⟩ := val_four g p (seed W.h) w ⟨t, by omega⟩ lh em run' rs' vw₂ _ rho sid e₃ give' got' im N img (by rw [e₃₂]; rfl)
    (fun j ne => by
      obtain a | rfl | rfl := tri j
      · have l := a.trans uh
        rw [min_eq_right l.le, max_eq_left l.le, e₃₃ j a, hg', if_pos l, lk₂ j a]
        exact (map_idx (mem_above.2 l) _).trans (by rw [if_neg uh.ne']; rfl)
      · rw [min_eq_right uh.le, max_eq_left uh.le, e₃₁, hg', if_pos uh, lk₁, id_symm]
        exact map_idx (mem_above.2 uh) _
      · exact absurd rfl ne) gz' drawn (kept _ hD) (fine _ (.inr rfl))
  refine wp_at rfl e (wp_at rfl e' ?_)
  clear e e'
  refine wp_run _ (by repeat' first | exact Sure.H _ | exact Sure.pure _ | exact Sure.need _ | apply sure_each | apply Sure.bind | apply Sure.mapM | intro _) rfl ?_
  generalize viewAt g (viewAt g vw₂ 3 fun j => .three (e₃ j)) 4 _ = vw₄ at v₄ v₄' ⊢
  generalize hpub : (⟨rho, sid, fun j => ((e₃ j).rootId, (e₃ j).pairIds, (e₃ j).sessionKey), im⟩ : Public (setting ρ W)) = pub at v₄ v₄' ⊢
  let gid : Dig := g (.h (.group (g (.h (.description p))) vw₄ (g (.h (.publicValues pub)))))
  let box (j : Fin ρ.n) : Box := (.replicate (32 * secretLength (G := setting ρ W) j) 0, 0)
  let a₅ (j : Fin ρ.n) : Box × W.identity.Sig := (box j, sigAt w y j "certify" (g (.h (.certify gid (number (G := setting ρ W) j) (box j)))))
  refine wp_run a₅ (by repeat' first | exact Sure.H _ | exact Sure.pure _ | exact Sure.need _ | apply sure_each | apply Sure.bind | apply Sure.mapM | intro _) (val_each g _ _ _ fun j => by
    simp only [val_bind, val_H, Option.bind_some, val_pure]; rw [val_signed w (said_certify ..)]; rfl) ?_
  refine wp_run (take 48 (g (.f (muAt g ⟨rho, g (.a rho), 0⟩ (format [] []) ++ w1Encode 0))))
    (by unfold Sure; exact fun _ _ _ => trivial) rfl (wp_pure fun q hq z c => ?_)
  subst hpub
  obtain ⟨f₁, f₂, f₃⟩ := up a₅ (b, s₄) (b', s₄')
  refine final_passes (r := ⟨vw₄, _, update (update a₅ u (b, s₄)) W.h (b', s₄')⟩)
    ?_ hq ?_ (fun j => ⟨(listed j).2.1, ?_⟩) (fun j => ?_) c
  · exact ⟨hN, ⟨W.h, gh, .inr rfl, by simpa [uh.ne] using hR⟩, by simp, by simp [under, sessionIds]⟩
  · show ∑ C, im C = 0
    rw [← add_sum_erase _ _ (mem_univ D), ← him]
    simp only [if_true]
    rw [sum_congr rfl fun C c => if_neg (mem_erase.1 c).1, neg_add_cancel]
  · dsimp only
    obtain a | rfl | rfl := tri j
    exacts [by rw [f₃ j a]; exact List.length_replicate, by rw [f₁]; exact len, by rw [f₂]; exact len']
  · dsimp only
    obtain a | rfl | rfl := tri j
    · rw [f₃ j a, p₃ j a]; exact verify_sig w (said_certify ..)
    · rw [f₁, p₁]; exact v₄
    · rw [f₂, p₂]; exact v₄'
end Rime.Witness.Controls.Tight
