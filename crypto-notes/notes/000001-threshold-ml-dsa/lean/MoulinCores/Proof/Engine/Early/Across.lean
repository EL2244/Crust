import MoulinCores.Proof.Engine.Early.Plan

/-! # From the functionality to the translator's copy, with the three further calls -/
noncomputable section
namespace MoulinCores.Run.Soon
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread Core
open scoped ENNReal
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key}
  {Φ : F.Copy C C' → Desk F.rings → Prop}
/-- The answer to a further call, which changes no state. -/
def answer (s : F.Front) (f : (F.setting C C').Func) (fact : Prop) : (x : More) → O F C C' (x.Reply F)
  | .peek a v => look (.hash (.weights a v)) | .fixed a => pure (s.Fixed f a) | .fact => pure fact
omit D in
theorem moreL_eq (x) (u : Left F C C') : moreL x u = (·, u) <$> answer u.1.toFront u.2 True x := by cases x <;> rfl
omit D in
theorem moreR_eq (x) (u : Core.Right F C C') : moreR Φ x u = (·, u) <$> answer u.1.1.toFront u.1.1.func (Φ u.1.1 u.1.2.1) x := by cases x <;> rfl
omit D in
theorem answer_congr {s : F.Front} {f f' : (F.setting C C').Func} {a a' : Prop} (h : ∀ y, s.Fixed f y ↔ s.Fixed f' y) (e : a ↔ a') (x) :
    answer s f a x = answer s f' a' x := by
  cases x
  exacts [rfl, congrArg pure (propext (h _)), congrArg pure (propext e)]
omit D in
theorem fixed_of {s : F.Front} {f f' : (F.setting C C').Func} {a} (h : ∀ rid b, f.records rid = some b →
    ∃ b', f'.records rid = some b' ∧ b'.x = b.x ∧ b'.stage = b.stage ∧ b'.given = b.given) : s.Fixed f a → s.Fixed f' a := by
  rintro ⟨o, rid, b, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨b', e, x, st, gi⟩ := h rid b h₂
  exact ⟨o, rid, b', h₁, e, x ▸ h₃, h₄, h₅, st ▸ h₆, gi ▸ h₇⟩

/-! ## Late draws on the left -/
section Left
open LateLeft LateLeft.Streams CoreLeft
def wide' (N : Counts) (key : Key) (k : (x : F.Turn (F.setting C C').Adv) → Left F C C' → O F C C' (x.Reply (F.Dg × ℕ) (Adv.Ans _) × Left F C C')) :
    (x : Q F C C') → Left F C C' → O F C C' (QV F C C' x × Left F C C')
  | .inl x, u => CoreLeft.wide N key k x u
  | .inr x, u => moreL x u
omit D in
theorem odds_wide' (A : Prog (Q F C C') (QV F C C') Prop) (k) (u : Left F C C') (T) :
    odds A (widest (wider (host k (·.1.desk.book)) (extraL N key)) moreL) (u, T) =
      mean (lawWith (ro ν) (Prod.fst <$> A.serve (wide' N key k) u) T) fun r => ind r.1 := by
  have : widest (wider (host k (·.1.desk.book)) (extraL N key)) moreL = under (ro ν) (wide' N key k) := funext₂ fun x u => by
    rcases x with (((z | x) | x) | x) | x <;> rfl
  rw [mean_lawWith_map, mean_lawWith_serve, Soon.odds, this]
omit D in
theorem fixed_patch (s : F.Front) (f : (F.setting C C').Func) (m a) : s.Fixed (patchF key m f) a ↔ s.Fixed f a :=
  ⟨fixed_of fun rid b e => by
    obtain ⟨b', e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨b', e', rfl, rfl, rfl⟩, fixed_of fun rid b e => ⟨patchB key m b, congrArg (Option.map _) e, rfl, rfl, rfl⟩⟩
theorem noise' (g : Given X) (A : Prog (Q F C C') (QV F C C') Prop) (t) :
    (Prod.fst <$> A.serve (wide' N key (Over.left N X key)) ({}, first t)).Same (Prod.fst <$> A.serve (wide' N key (midLeft N X key)) ({}, first t)) :=
  serve_cells (k := wide' N key (Over.left N X key)) (k' := wide' N key (midLeft N X key)) (patch key) post (fun u => Tied X u.1 u.2)
    (fun x u hu => by
      rcases x with (x | x) | x
      exacts [(code_cells g keeps x u hu).1, leaves_mono (extra_good hu x) fun _ a => a.1.1,
        by rw [wide', moreL_eq]; exact leaves_map (leaves_all _ fun _ => hu)])
    (fun x u hu => by
      rcases x with (x | x) | x
      · exact (code_cells g keeps x u hu).2
      · exact .inl ⟨leaves_mono (extra_good hu x) fun r a => post_congr (fun o j => by unfold LateLeft.Pending; rw [a.2.1]) a.1.2, extra_patch hu x⟩
      · refine .inl ⟨by rw [wide', moreL_eq]; exact leaves_map (leaves_all _ fun _ => rfl), fun m => ?_⟩
        simp only [wide', moreL_eq, Functor.map_map]
        exact congrArg _ (answer_congr (fixed_patch _ _ m) .rfl x))
    A ({}, first t) 0 (tied_first t) fun a => if_neg fun ⟨_, _, e, _⟩ => nomatch e
theorem left' (g : Given X) (A : Prog (Q F C C') (QV F C C') Prop) : (mean (unif _) fun t => odds A (soonL N X key) (({}, first t), fun _ => none)) ≤
    odds A (widest (coreLL N X key) moreL) (({}, first fun _ => (default, 0)), fun _ => none) := by
  have no (t rid) : ¬ Born (first (F := F) (C := C) (C' := C') t) rid := fun ⟨_, _, e, _⟩ => nomatch e
  have a := serve_fill (k := wide' N key (midLeft N X key)) (k' := wide' N key (written N X key)) fill (fun u => Inv X u.2)
    (fun x u hu => by
      rcases x with (x | x) | x
      exacts [(code_step g key x u hu).1, leaves_mono (extra_kept hu x) fun _ a => a.1,
        by rw [wide', moreL_eq]; exact leaves_map (leaves_all _ fun _ => hu)])
    (fun x u hu => by
      rcases x with (x | x) | x
      exacts [(code_step g key x u hu).2, idle (fun t => extra_hid x _) (extra_kept hu x),
        idle (fun t => by
          simp only [wide', moreL_eq, Functor.map_map]
          exact congrArg _ (answer_congr (fun _ => .rfl) .rfl x)) (by rw [wide', moreL_eq]; exact leaves_map (leaves_all _ fun _ => hu.kept))])
    A ({}, first fun _ => (default, 0)) (inv_first _)
  have b := (Prog.Same.serve_host A (k := wide' N key (lateLeft N X key)) (k' := wide' N key (written N X key)) (fun x u => by
      rcases x with (x | x) | x
      exacts [code_written key x u, .refl _, .refl _]) ({}, first fun _ => (default, 0))).map Prod.fst
  simp only [odds_wide']
  rw [b _ _ _, ← ((fill_same _ _).symm.trans a) _ _ _, mean_lawWith_sample_seq]
  refine le_of_eq (congrArg _ (funext fun t => ?_))
  rw [show hidOf (first fun _ => (default, 0)) t = t from funext fun rid => if_neg (no _ rid), noise' g A t _ _ _]
  rfl
end Left

/-! ## The two sides with late draws agree -/
open CoreSide in
theorem sim' (G : Given X) (hΦ : ∀ l r, Over.Rel N X key l r → Φ r.1.1 r.1.2.1) :
    Under (widest (coreLL N X key) moreL) (({}, first fun _ => (default, 0)), fun _ => none) (widest (coreRL N X key) (moreR Φ)) startR := by
  refine Sim.under (Rel := Wide N X key) (fun x l r R => ?_) ⟨simFirst p F C C' X N key, nofun, nofun⟩
  obtain ⟨⟨s, u⟩, T⟩ := l
  obtain ⟨⟨⟨cp, W, V, y⟩, K⟩, T'⟩ := r
  obtain ⟨R, hK⟩ := R
  obtain rfl : T = T' := R.tables
  have keep {u'} (k : Step u u') : Keyed u' K := by unfold Keyed; rw [k.1, k.2]; exact hK
  have lift (x) (cp' : Coupled (fun a b => a.1 = b.1 ∧ Over.Rel N X key a.2 b.2) 1 0 (Over.hostLL N X key x ((s, u), T))
      (Over.hostRL N X key x ((cp, W, V, y), T))) (st : ∀ r ∈ (Over.hostLL N X key x ((s, u), T)).support, Step u r.2.1.2) :
      Coupled (fun a b => a.1 = b.1 ∧ Wide N X key a.2 b.2) 1 0 (Core.coreLL N X key (.inl x) ((s, u), T))
        (Core.coreRL N X key (.inl x) (((cp, W, V, y), K), T)) := by
    rw [show Core.coreLL N X key (.inl x) ((s, u), T) = (Over.hostLL N X key x ((s, u), T)).map id from (PMF.map_id _).symm]
    exact Coupled.map ((coupled_with cp' st).mono (fun a b r => ⟨r.1.1, r.1.2, keep r.2⟩) le_rfl le_rfl)
  have turn (x) (ag : Over.Agree N X key x) := lift (.inl (.inr x)) (ag _ _ R) fun r hr => by
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact step_late x s u T z hz
  rcases x with (((z | x) | z) | x) | x
  rotate_right
  · refine Coupled.map (?_ : Coupled (fun a b => a.1.1 = b.1.1 ∧ Wide N X key (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (Over.law (moreL x (s, u)) T) (Over.law (moreR Φ x ((cp, W, V, y), K)) T))
    have back {rid b} (e : cp.func.records rid = some b) : ∃ B, u.records rid = some B ∧ RecRel B b := by
      rcases z : u.records rid with _ | B
      · cases e.symm.trans (R.twin.record_none z)
      · obtain ⟨b', e', k⟩ := R.twin.record z
        cases e.symm.trans e'; exact ⟨B, rfl, k⟩
    rw [moreL_eq, moreR_eq, show cp.toFront = s.toFront from R.front, answer_congr (f := cp.func) (f' := u) (a' := True) (fun _ => ⟨fixed_of fun rid b e => by
      obtain ⟨B, e', k⟩ := back e; exact ⟨B, e', k.x, k.stage, k.given⟩, fixed_of fun rid B e => by
      obtain ⟨b, e', k⟩ := R.twin.record e; exact ⟨b, e', k.x.symm, k.stage.symm, k.given.symm⟩⟩) (iff_true_intro (hΦ _ _ R))]
    exact coupled_same_map _ fun r _ g => ⟨rfl, R.grow g, hK⟩
  · refine lift _ (simHash p F C C' X N key z _ _ R) fun r hr => ?_
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact lawWith_leaves (P := fun r => Step u r.2.2) (Unread.leaves_map (Unread.leaves_all _ fun _ => .refl u)) T z hz
  · refine turn x ?_
    rcases x with z | ⟨x, y⟩ | j | ⟨j, o | o⟩ | ⟨j, n⟩ | ⟨j, n⟩ | ⟨x, m⟩ | z
    · exact simSmall p F C C' X N key _ G trivial
    · exact simSmall p F C C' X N key _ G trivial
    · exact simSmall p F C C' X N key _ G trivial
    · exact simStart valuesOut lawNonces lawKits p F C C' X N key _ G trivial
    · exact simSmall p F C C' X N key _ G trivial
    · exact simCollect valuesShown valuesOut p F C C' X N key _ G trivial
    · exact simSmall p F C C' X N key _ G trivial
    · exact simLate valuesShown valuesOut p F C C' X N key _ G trivial
    · by_cases hz : ∃ j m x y, z = .enter j m x y
      · obtain ⟨j, m, x, y, rfl⟩ := hz; exact simEnter lawCores valuesTerms valuesOut p F C C' X N key _ G trivial
      · refine simEngine valuesShown valuesTerms p F C C' X N key _ G ?_
        cases z <;> first | trivial | exact hz ⟨_, _, _, _, rfl⟩
  · have e₁ : Over.hostLL N X key (.inr z) ((s, u), T) = .pure ((s.desk.book.key, s.desk.book.signed), (s, u), T) := PMF.pure_map ..
    have e₂ : Over.hostRL N X key (.inr z) ((cp, W, V, y), T) = .pure ((W.book.key, W.book.signed), (cp, W, V, y), T) := PMF.pure_map ..
    refine lift _ (by rw [e₁, e₂]; exact Coupled.pure ⟨by rw [show W.book = _ from R.desks.book]; rfl, R⟩) fun r hr => ?_
    rw [e₁] at hr
    rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact .refl u
  · refine Coupled.map (?_ : Coupled (fun a b => a.1.1 = b.1.1 ∧ Wide N X key (a.1.2, a.2) (b.1.2, b.2)) 1 0
      (Over.law (Core.extraL N key x (s, u)) T) (Over.law (Core.extraR N key x ((cp, W, V, y), K)) T))
    cases x with
    | front => exact Coupled.pure ⟨R.front.symm, R, hK⟩
    | tags k dl => exact Coupled.pure ⟨rfl, wide_tags R hK k dl⟩
    | book x => exact wide_book R hK x
    | signer j a ν κ => exact Coupled.pure ⟨signer_eq valuesShown valuesOut valuesLoose G R hK a ν κ, R, hK⟩
    | helper j m =>
      refine Coupled.pure ⟨?_, R, hK⟩
      have t : Over.StandRel (u.stand j m) (cp.func.stand j m) := R.twin.stand j m
      dsimp only
      rcases z : u.stand j m with _ | _ | _ | _ | out <;> rcases z' : cp.func.stand j m with _ | _ | _ | _ | out' <;> rw [z, z'] at t <;>
        first | rfl | exact t.elim | exact congrArg some (helper_eq valuesOut valuesLoose G R z z') | cases t
    | fine => exact Coupled.pure ⟨propext ⟨fun _ => fine valuesShown valuesLoose G R, fun _ => trivial⟩, R, hK⟩


/-! ## Late draws on the right, and the values of loose places -/
open LateRight
omit D in
theorem more_hid (hid : ∀ c t W, Φ { c with func := { c.func with hid := t } } W ↔ Φ c W) (x) (c : F.Copy C C') (t w k) :
    moreR Φ x ((setH t c, w), k) = (·, (setH t c, w), k) <$> answer c.toFront c.func (Φ c w.1) x := by
  rw [moreR_eq]; exact congrArg _ (answer_congr (fun _ => .rfl) (hid ..) x)
theorem right' (g : Given X) (hid : ∀ c t W, Φ { c with func := { c.func with hid := t } } W ↔ Φ c W) :
    Under (widest (coreRL N X key) (moreR Φ)) startR (widest (coreR N X key) (moreR Φ)) startR := by
  intro α A φ _
  let fillC (u : Core.Right F C C' × Tab (ZV F C C')) : PMF (Core.Right F C C' × Tab (ZV F C C')) :=
    (fill u.1.1.1).map fun c => (((c, u.1.1.2), u.1.2), u.2)
  have main := under_fill (E := widest (coreR N X key) (moreR Φ)) (L := widest (coreRL N X key) (moreR Φ)) fillC (fun u => InvH X (u.1.1, u.2)) ?_ ?_ A startR inv_start
  · rw [show fillC startR = (fill (firstRight : Over.Right F C C').1).map _ from rfl, fill_first, PMF.pure_map, PMF.pure_bind] at main
    have := congrArg (fun l => mean l φ) main
    simp only [mean_map] at this
    exact this.ge
  · rintro ((x | x) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ h r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rotate_right
    · rw [moreR_eq] at hy
      obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨h.1, fun rid z a => grows ν _ (h.2 rid z a) y' hy'⟩
    · exact keeps_host g key x _ h y hy
    · obtain ⟨st, W, e, -⟩ := lawWith_leaves (extra_leaves (N := N) key x c w k) T y hy
      refine ⟨by dsimp only; rw [e]; exact h.1.store st W, fun rid z a => grows ν _ (h.2 rid z ?_) y hy⟩
      dsimp only at a; rwa [e] at a
  · rintro ((x | x) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ h
    rotate_right
    · have e : (sample (unif (Hid F)) >>= fun m => moreR Φ x ((setH (mix c.func m) c, w), k)).Same (moreR Φ x ((c, w), k) >>= fun r =>
          (fun m => (r.1, (setH (mix r.2.1.1.func m) r.2.1.1, r.2.1.2), r.2.2)) <$> sample (unif (Hid F))) := by
        simp only [more_hid hid, moreR_eq x ((c, w), k), map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        exact Prog.Same.sample_comm _ _ _
      have := congrArg (PMF.map fun r => (r.1.1, r.1.2, r.2)) (e _ (ro ν) T)
      simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
      simpa only [fillC, LateRight.fill, widest, under, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := congrArg (PMF.map fun r => (r.1, (r.2.1, k), r.2.2)) (step_host (N := N) g key x _ h)
      simpa only [fillC, fillH, widest, wider, Core.beside, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have e : (sample (unif (Hid F)) >>= fun m => extraR N key x ((setH (mix c.func m) c, w), k)).Same (extraR N key x ((c, w), k) >>= fun r =>
          (fun m => (r.1, (setH (mix r.2.1.1.func m) r.2.1.1, r.2.1.2), r.2.2)) <$> sample (unif (Hid F))) := by
        simp only [extra_hid, map_eq_pure_bind]
        refine (Prog.Same.sample_comm _ _ _).trans (same_right (extra_leaves key x c w k) ?_)
        rintro r ⟨st, W, e, -⟩
        rw [e]; exact .refl _
      have := congrArg (PMF.map fun r => (r.1.1, r.1.2, r.2)) (e _ (ro ν) T)
      simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
      simpa only [fillC, LateRight.fill, widest, wider, under, PMF.bind_map, PMF.map_comp, comp_def] using this

open TauRight Wired in
theorem tau' (g : Given X) (hid : ∀ c t W, Φ { c with func := { c.func with hid := t } } W ↔ Φ c W) (A : Prog (Q F C C') (QV F C C') Prop) :
    (mean (unif _) fun τ => odds A (widest (@coreR (D.withTau F τ) p F C C' N X key) (moreR Φ)) startR) = odds A (soonT N X key Φ) startR := by
  let E (x : Q F C C') (u : (Core.Right F C C' × Tab (ZV F C C')) × (F.Dg → F.Values)) :=
    (widest (@coreR (D.withTau F u.2) p F C C' N X key) (moreR Φ) x u.1).map fun r => (r.1, r.2, u.2)
  let fillT (u : Core.Right F C C' × Tab (ZV F C C')) : PMF ((Core.Right F C C' × Tab (ZV F C C')) × (F.Dg → F.Values)) :=
    (unif (Cells F)).map fun m => ((((setH (hidS X u.1.1.1.func m) u.1.1.1, u.1.1.2), u.1.2), u.2), tauS X u.1.1.1.func m)
  have lift {γ : Type} {c : F.Copy C C'} {T} {S : Cells F → O F C C' (γ × Core.Right F C C')} {L : O F C C' (γ × Core.Right F C C')}
      (e : (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X c.func m)) <$> S m).Same (L >>= fun r =>
        (fun m => (r.1, ((setH (hidS X r.2.1.1.func m) r.2.1.1, r.2.1.2), r.2.2), tauS X r.2.1.1.func m)) <$> sample (unif (Cells F)))) :
      ((unif (Cells F)).bind fun m => (lawWith (ro ν) (S m) T).map fun r => (r.1.1, (r.1.2, r.2), tauS X c.func m)) =
        (lawWith (ro ν) L T).bind fun r => (fillT (r.1.2, r.2)).map (r.1.1, ·) := by
    have := congrArg (PMF.map fun r => (r.1.1, (r.1.2.1, r.2), r.1.2.2)) (e _ (ro ν) T)
    simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
    simpa only [fillT, PMF.map_comp, comp_def] using this
  have main := under_fill (E := E) (L := soonT N X key Φ) fillT (fun u => LateRight.Good X u.1.1.1 ∧ Zero u.1.1.1.func) ?_ ?_ A startR
    ⟨inv_start.1, ⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩
  · have a (τ) (u) : (lawWith E A (u, τ)).map Prod.fst = (lawWith (widest (@coreR (D.withTau F τ) p F C C' N X key) (moreR Φ)) A u).map Prod.fst := by
      rw [← lawWith_abs (·, τ) (h' := E) (fun _ _ => rfl) A u, PMF.map_comp]; rfl
    have b (m : Cells F) : hidS X (firstRight : Over.Right F C C').1.func m = (firstRight : Over.Right F C C').1.func.hid :=
      funext fun rid => Prod.ext rfl (funext fun y => if_neg (lo_none rfl y))
    have c (m : Cells F) : tauS X (firstRight : Over.Right F C C').1.func m = fun rid => (m rid).2 := funext₂ fun rid y => if_neg (lo_none rfl y)
    have := congrArg (fun l => mean l ind) main
    simp only [fillT, PMF.bind_map, comp_def, a, mean_bind, mean_map] at this
    refine .trans ?_ this
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow ..).symm, mean_unif_prod]
    refine .trans (mean_const (unif (F.Dg → F.Values)) _).symm (congrArg _ (funext fun _ => congrArg _ (funext fun τ => ?_)))
    show _ = mean (lawWith (widest (@coreR (D.withTau F (tauS X (firstRight : Over.Right F C C').1.func _)) p F C C' N X key) (moreR Φ)) A
      (((setH (hidS X (firstRight : Over.Right F C C').1.func _) _, _), _), _)) _
    rw [b, c]; rfl
  · rintro ((((y | x) | _) | x) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ ⟨h, z⟩ r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    rotate_right
    · rw [moreR_eq] at hy
      obtain ⟨y', -, rfl⟩ := mem_lawWith_map.1 hy
      exact ⟨h, z⟩
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨y', -, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨h, z⟩
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hv
      exact served_ends (.of (keeps_own g h z x)) key w T y' hy'
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain rfl := mem_lawWith_pure.1 hv
      exact ⟨h, z⟩
    · obtain ⟨st, W, e, s⟩ := lawWith_leaves (@extra_leaves (D.withTau F (ownTau c)) p F C C' N key x c w k) T y hy
      dsimp only
      rw [e]
      refine ⟨h.store st W, ?_, z.2⟩
      rcases s with rfl | ⟨d, rfl⟩
      exacts [z.1, bare_tagged z d]
  · rintro ((((y | x) | _) | x) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ ⟨h, z⟩
    rotate_right
    · have := lift (c := c) (T := T) (S := fun m => moreR Φ x ((setH (hidS X c.func m) c, w), k)) (L := moreR Φ x ((c, w), k)) (by
        simp only [more_hid hid, moreR_eq x ((c, w), k), map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        exact Prog.Same.sample_comm _ _ _)
      simpa only [fillT, E, widest, under, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := lift (c := c) (T := T) (S := fun m => (·, (setH (hidS X c.func m) c, w), k) <$> hashed y) (L := (·, (c, w), k) <$> hashed y) (by
        simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
        exact Prog.Same.sample_comm _ _ _)
      simpa only [fillT, E, widest, wider, Core.beside, Over.host, under, lawWith_map, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have s := ((step_own (N := N) g h z x).serve (k := fun
        | .inl (.inl z), w => (·, w) <$> hashed z
        | .inl (.inr x), w => (Draws.move C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
        | .inr z, w => (·, w) <$> port (call z)) w).map fun r => (r.1.1, ((r.1.2.1, r.2), k), r.1.2.2)
      simp only [serve_seq, serve_sample, serve_map, later, bind_map_left, _root_.map_bind, Functor.map_map] at s
      have := lift (c := c) (T := T) (S := fun m => (fun r => (r.1, r.2, k)) <$>
        @served (D.withTau F (tauS X c.func m)) p F C C' N key (@starMove (D.withTau F (tauS X c.func m)) p F C C' N X) x (setH (hidS X c.func m) c, w))
        (L := (fun r => (r.1, r.2, k)) <$> served N key (Copy.move N X) x (c, w)) (by
          simp only [Over.served, serveWire, bind_map_left, Functor.map_map]
          exact s)
      simpa only [fillT, E, widest, wider, Core.beside, Over.host, under, lawWith_map, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := lift (c := c) (T := T) (S := fun m => pure ((w.1.book.key, w.1.book.signed), (setH (hidS X c.func m) c, w), k))
        (L := pure ((w.1.book.key, w.1.book.signed), (c, w), k)) (.of_eq (by simp only [LawfulMonad.pure_bind, map_pure, map_eq_pure_bind]))
      simpa only [fillT, E, widest, wider, Core.beside, Over.host, under, lawWith_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := lift (c := c) (T := T) (S := fun m => @extraR (D.withTau F (tauS X c.func m)) p F C C' N key x ((setH (hidS X c.func m) c, w), k))
        (L := extraT N key x ((c, w), k)) (by
          simp only [@extra_hid (D.withTau F _), extra_own h z, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
          refine (Prog.Same.sample_comm _ _ _).trans (same_right (@extra_leaves (D.withTau F (ownTau c)) p F C C' N key x c w k) ?_)
          rintro r ⟨st, W, e, -⟩
          rw [e]; exact .refl _)
      simpa only [fillT, E, widest, wider, under, PMF.bind_map, PMF.map_comp, comp_def] using this

end MoulinCores.Run.Soon

namespace MoulinCores.Run
open Common Soon
theorem across : Across := fun D p F C C' X N key Φ A g h => by
  rw [← tau' g h.hid]
  exact mean_mono _ fun τ _ => (@left' (D.withTau F τ) p F C C' N X key g A).trans
    (((@sim' (D.withTau F τ) p F C C' N X key Φ g (h.rel τ)).trans (@right' (D.withTau F τ) p F C C' N X key Φ g h.hid)) Prop A ind ind_le_one)

end MoulinCores.Run
