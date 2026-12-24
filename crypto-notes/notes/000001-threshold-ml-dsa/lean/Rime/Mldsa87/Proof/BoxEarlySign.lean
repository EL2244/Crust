import Rime.Mldsa87.Proof.BoxEarlyBase
import Rime.Mldsa87.Proof.BoxEarlyLaw
import Rime.Mldsa87.Proof.BoxEarlyRoute
open Common.Hop Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Box.Soon
open Classical Function Shared.Games Shared.GamesRime Common Rime.Core.Mix
open Rime.Mldsa87.Tokens (realHead)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W)) {rho : Key} {A : Mat} (g : (z : Deep ρ W) → z.Ans)
  {r : Fin 64} {E : Pair} {img : Option (PieceSet (Gs ρ W) → Vec 8 Fq)} {shares : Fin ρ.n → Option (Pieces ρ W)} {b : Book ρ W}
  {body : Fin W.qC → Body ρ} {x : Kept ρ W}

def seen (z : Cell ρ W) : z.Ans := Hop.eval g (route z)
theorem filter_all {α : Type} (o : Option α) : o.filter (fun _ => true) = o := by cases o <;> rfl
abbrev host := holding C' false (real ρ false) fun _ => True
def Step (c : Call ρ W) (rho : Key) (A : Mat) (r : Fin 64) (E : Pair) (img : Option (PieceSet (Gs ρ W) → Vec 8 Fq))
    (shares : Fin ρ.n → Option (Pieces ρ W)) (b : Book ρ W) (body : Fin W.qC → Body ρ) (x : Kept ρ W) : Prop :=
  ∀ (F : c.Reply × State ρ W → ℝ≥0∞) (F' : c.Reply × Front ρ W (Kept ρ W) → ℝ≥0∞),
    (∀ r s c p, Mixed rho A s c p → F (r, s) ≤ Core.Mix.mix c p fun t => F' (r, t)) →
    avg (fixed (seen g) (answer C' c ⟨rho, A, some (some (r, E)), img, shares, false, b, body, x.bares⟩)) F ≤
      avg (fixed g (host C' c ⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩)) F'
theorem Sound.book (h : Sound A shares b body x) {b' : Book ρ W} (ok : b'.Ok) (e : b'.toks = b.toks) (z) :
    Sound A shares b' body { x with bares := z } :=
  ⟨ok, fun n i S t => h.lead n i S (e ▸ t), fun n i S t => h.rest n i S (e ▸ t), fun n y t => h.core n y (e ▸ t)⟩
theorem Sound.made (h : Sound A shares b body x) {n} (f : b.fresh = some n) {y} {body' x'} (hy : ∀ z ∈ y, z.1 ∈ honest z.2)
    (old : ∀ m, m ≠ n → body' m = body m ∧ x'.head m = x.head m ∧ x'.body m = x.body m)
    (new : ∀ i S, y = some (i, S) → (Leads i S → x'.head n = realHead A (body' n)) ∧ (¬ Leads i S → x'.body n = body' n) ∧
      (shares i).isSome ∧ ∀ k, (body' n).x k ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support) : Sound A shares (b.made n y) body' x' := by
  have at' {m z} (t : (b.made n y).toks m = some z) : m = n ∧ y = some z ∨ m ≠ n ∧ b.toks m = some z := by
    by_cases e : m = n
    · subst e; exact .inl ⟨rfl, by simpa [Book.made] using t⟩
    · exact .inr ⟨e, by simpa [Book.made, e] using t⟩
  refine ⟨h.ok.made f hy, fun m i S t l => ?_, fun m i S t l => ?_, fun m z t => ?_⟩ <;> rcases at' t with ⟨rfl, e⟩ | ⟨ne, e⟩
  · exact (new i S e).1 l
  · rw [(old m ne).1, (old m ne).2.1]; exact h.lead m i S e l
  · exact (new i S e).2.1 l
  · rw [(old m ne).1, (old m ne).2.2]; exact h.rest m i S e l
  · exact (new z.1 z.2 e).2.2
  · rw [(old m ne).1]; exact h.core m z e
variable (h : Checked shares) (h' : Sound A shares b body x)
include h h'
theorem commit_step (i S) : Step C' g (.commit i S) rho A r E img shares b body x := by
  intro F F' H
  by_cases c : ∃ n, b.fresh = some n ∧ i ∈ honest S ∧ ∀ j ∉ W.C, (shares j).isSome
  · obtain ⟨n, e, c⟩ := c
    have f : Front.fresh (⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩ : Front ρ W (Kept ρ W)) i S = some n := by
      simp only [Front.fresh, e, Option.filter_eq_some_iff, true_and, decide_eq_true_eq]; exact ⟨nofun, c⟩
    have mine : (shares i).isSome := c.2 i (Finset.mem_sdiff.1 c.1).2
    simp only [answer, holding, e, f, if_pos c, fixed_map, fixed_sample, fixed_draw, avg_map', avg_bind']
    rw [avg_body]
    refine avg_mono _ fun v => ?_
    cases v
    · by_cases l : Leads i S
      · simp only [l, Bool.false_eq_true, if_false, if_true, fixed_map, fixed_sample, avg_map', implies_true, not_true, decide_false]
        refine avg_le_avg fun y hy => alive H (x := { x with head := update x.head n (realHead A y) }) h
          (h'.made e (fun z hz => Option.some.inj hz ▸ c.1) (fun m ne => by simp [ne]) fun _ _ t => ?_)
        cases t
        exact ⟨fun _ => by simp, fun k => absurd l k, mine, by simpa using cores_support hy⟩
      · simp only [l, Bool.false_eq_true, if_false, fixed_map, fixed_sample, avg_map']
        refine avg_le_avg fun y hy => alive H (x := { x with body := update x.body n y }) h
          (h'.made e (fun z hz => Option.some.inj hz ▸ c.1) (fun m ne => by simp [ne]) fun _ _ t => ?_)
        cases t
        exact ⟨fun k => absurd k l, fun _ => by simp, mine, by simpa using cores_support hy⟩
    · simp only [if_true, fixed_pure, avg_pure]
      exact alive H h (h'.made e nofun (fun _ _ => ⟨rfl, rfl, rfl⟩) nofun)
  · have f : Front.fresh (⟨⟨rho, A, r, E⟩, true, img, shares, false, b, x⟩ : Front ρ W (Kept ρ W)) i S = none := by
      simp only [Front.fresh, Option.filter_eq_none_iff, decide_eq_true_eq]; exact fun n e k => c ⟨n, e, k.2⟩
    simp only [answer, holding, f]
    cases e : b.fresh with
    | none => exact sure H h h'
    | some n => simp only [if_neg fun k => c ⟨n, e, k⟩]; exact sure H h h'
variable (cut : ∀ N, keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt N → ∀ c, admissible ρ.filt c →
  ∀ x ∈ (sampLaw (32 * ρ.V, 1) (ρ.V, 1)).support, ∀ u, Constants.acceptCut ρ.Z ρ.L ρ.lnMZ c N x u = accept ρ.Z ρ.L ρ.lnMZ c N x u)
include cut
theorem flags_at {n i S} (t : b.toks n = some (i, S)) (c : Fin ρ.K → Option Challenge) (hc : ∀ k, ∀ y ∈ c k, admissible ρ.filt y) :
    flags c (shareOf ((shares i).getD 0) i S) (body n).x = (unif (Fin ρ.K → Fin 64 → B 8)).map fun r k =>
      (c k).any fun y => accept ρ.Z ρ.L ρ.lnMZ y (shareOf ((shares i).getD 0) i S) ((body n).x k) (r k) := by
  obtain ⟨p, e⟩ := Option.isSome_iff_exists.1 (h'.core n _ t).1
  refine flags_eq _ _ _ fun k y hy => cut _ ?_ y (hc k y hy) _ ((h'.core n _ t).2 k)
  rw [show shares i = some p from e]
  exact h i p e S (Finset.mem_sdiff.1 (h'.ok.tok n _ t).2).1
theorem askOff_step (n ct c) : Step C' g (.askOff n ct c) rho A r E img shares b body x := by
  intro F F' H
  simp only [answer, holding, Bool.false_eq_true, not_false_eq_true, decide_true, filter_all]
  cases e : b.mayOff n ct with
  | none => exact sure H h h'
  | some y =>
    obtain ⟨i, S⟩ := y
    obtain ⟨t, l, -⟩ := Book.mayOff_iff.1 e
    simp only [fixed_draw, avg_bind']
    refine avg_mono _ fun v => ?_
    cases v
    · simp only [Bool.false_eq_true, if_false, fixed_draw, fixed_map, fixed_sample, avg_bind', avg_map', fixed_pure, avg_pure,
        Front.share, h'.rest n i S t l, flags_at h h' cut t _ fun k y hy => (Option.filter_eq_some_iff.1 hy).2]
      exact avg_mono _ fun u => alive H h (h'.book (h'.ok.note_off e _) rfl _)
    · exact sure H h (h'.book (h'.ok.stop (by rw [t]; rfl)) rfl _)
theorem ask_step (n tk mu) : Step C' g (.ask n tk mu) rho A r E img shares b body x := by
  intro F F' H
  simp only [answer, holding, Bool.false_eq_true, not_false_eq_true, decide_true, filter_all]
  cases e : b.may n tk mu with
  | none => exact sure H h h'
  | some y =>
    obtain ⟨i, a⟩ := y
    obtain ⟨t, -, l⟩ := h'.ok.may_seat e
    have hd : (if n = tk then x.head tk else realHead A (x.body n)) = realHead A (body n) := by
      split_ifs with k
      · exact k ▸ h'.lead n i _ t (l.1 k)
      · rw [h'.rest n i _ t fun u => k (l.2 u)]
    have digits : fixed (seen g) (each ρ.K fun k => cell (.digits tk mu k)) = .pure (g (.entry tk mu)).1 :=
      fixed_each_pure _ fun _ => rfl
    have spots (u : Mixes ρ) : fixed (seen g) (each ρ.K fun k => (fun y => pointAt A ρ.hidden mu (aim A a.total k y (u k))) <$>
        cell (.offset tk mu k)) = .pure (points A a.total mu (g (.offsets tk mu)) u) := fixed_each_pure _ fun _ => rfl
    have picks (y : Fin ρ.K → Bytes) : fixed (seen g) (each ρ.K fun k => pick (fun y => cell (.f y)) ρ.filt (y k)) =
        .pure fun k => pickOn (fun y => g (.f y)) ρ.filt (y k) := fixed_each_pure _ fun _ => fixed_pick _ (fun _ => rfl) _ _
    have picks' (y : Fin ρ.K → Bytes) : fixed g (each ρ.K fun k => pick (fun y => deep (.f y)) ρ.filt (y k)) =
        .pure fun k => pickOn (fun y => g (.f y)) ρ.filt (y k) := fixed_each_pure _ fun _ => fixed_pick _ (fun _ => rfl) _ _
    have same (u : Mixes ρ) (k c) (N : Pair) : modq ((body n).x k + blend (body n).r u (body n).g k).1 +
        scale c ((ρ.L : Fq)⁻¹ • modq N.1) = bare (body n) k (u k) c N := by
      rw [bare, blend, Prod.fst_add, Prod.fst_add, add_assoc ((body n).x k).1, add_comm ((body n).g k).1]
    have c₁ : fixed (seen g) (cell (.gm (head mu))) = .pure (g (.gm (head mu))) := rfl
    have c₂ : fixed (seen g) (cell (.ct tk mu)) = .pure (g (.entry tk mu)).2 := rfl
    have d₁ : fixed g (deep (.gm (head mu))) = .pure (g (.gm (head mu))) := rfl
    have d₂ : fixed g (deep (.entry tk mu)) = .pure (g (.entry tk mu)) := rfl
    have d₃ : fixed g (deep (.offsets tk mu)) = .pure (g (.offsets tk mu)) := rfl
    simp only [tested, fixed_bind, c₁, c₂, d₁, d₂, digits, PMF.pure_bind, fixed_pure, hd]
    by_cases c : Named tk mu (g (.gm (head mu))) ∧ low ρ.wb (g (.entry tk mu)).2 ∧ narrow (g (.entry tk mu)).1
    swap
    · rw [if_neg c, if_neg c]; exact sure H h h'
    rw [if_pos c, if_pos c]
    simp only [Option.elim_some, fixed_draw, avg_bind', realHead, avg_map']
    refine avg_mono _ fun v => ?_
    cases v
    · simp only [Bool.false_eq_true, if_false, Option.elim_some, picked, respond, fixed_bind, d₃, spots, picks, picks', PMF.pure_bind, fixed_map,
        fixed_sample, avg_bind', avg_map', fixed_pure, avg_pure, Front.share,
        flags_at h h' cut t _ fun k y hy => pickOn_admissible hy, Option.any_map, same]
      exact avg_mono _ fun u => alive H (x := { x with bares := _ }) h (h'.book (h'.ok.give e _ _) rfl _)
    · exact sure H h (h'.book (h'.ok.stop (by rw [t]; rfl)) rfl _)
end Rime.Mldsa87.Box.Soon
