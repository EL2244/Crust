import Graupel.Reshare.Strong.Witness.Runs
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: each entry of the record stands for a pick, and a released attempt has its point -/
noncomputable section
namespace Graupel.Reshare.Strong.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_map sure_bind sure_pure)
open Graupel.Mirror (pickVal)
open Graupel.Release.Marks.Up (point_of_pick)
open Graupel.Reshare.Mirror (release_opens)
open Graupel.Reshare.Control (inner Conf answer_log)
open Graupel.Reshare.Release (Entry Released)
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {g : (z : Oracles) → z.Ans} {α : Type}
  {w : Log (scheme F)} {core : Seat L → Core E L} {l : List (Entry L)}
attribute [local irreducible] Proof.Signer.least offsetPoint firstGood rings

variable (g w) in
/-- The machine of the entry ran steps W1 and W2 in the run of the entry, and it picked a challenge for the attempt. -/
def Marked (e : Entry L) : Prop := ∃ S msg rid I v k k' o z b p,
  Event.step (S := scheme F) e.1 e.2.1 (asked w.pub.1.pk e.1 S msg rid I) (Sum.inl (Output.openers v k k')) [.release v] ∈ w.events ∧
  Event.step (S := scheme F) e.1 e.2.1 (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares z)) [] ∈ w.events ∧
  bodiesOf w e.1 rid = some b ∧ pickVal (inner g) w.pub.1.A (Graupel.Control.digestOf (inner g) w.pub.1.pk msg) S rid b o e.2.2.1.attempt = some (some p)
variable (g) in
def Whole (W : Conf F) (l : List (Entry L)) : Prop := Traced g W.log (fun s => (W.state s).1) ∧ ∀ e ∈ l, Marked g W.log e
variable (core) in
/-- The entry names an attempt that is live in the last round of its run. -/
def Alive (e : Entry L) : Prop := ∃ s t rid view live k, (core e.1).held = some s ∧ s.run e.2.1 = .told t rid view live ∧
  live e.2.2.1.attempt = some k
theorem Whole.move {W : Conf F} (h : Whole g W l) (x) {e : x.Reply → List (Entry L)}
    (rule : ∀ y, ∀ q ∈ e y, Alive (fun s => (W.state s).1) q) : Sure g ((model F).answer x W) fun r =>
      Whole g r.2 (e r.1 ++ l) ∧ Stable W.log r.2.log := by
  have grow : Sure g ((model F).answer x W) fun r => r.2.log.pub = W.log.pub ∧ W.log.events ⊆ r.2.log.events := by
    cases x with
    | oracle z => exact ⟨rfl, List.Subset.refl _⟩
    | corrupt i => exact sure_pure.2 (by rw [if_neg fun c => c.1]; exact ⟨rfl, List.Subset.refl _⟩)
    | ideal _ x => exact x.elim
    | step i r x =>
      refine (answer_log W i r x).mono fun y u => ?_
      rcases u with u | ⟨_, _, u⟩ <;> rw [u]
      exacts [⟨rfl, List.Subset.refl _⟩, ⟨rfl, List.subset_cons_self ..⟩]
  refine ((h.1.move x).and grow).mono fun r ⟨⟨a, stable⟩, pub, sub⟩ => ⟨⟨a, fun q m => ?_⟩, stable⟩
  obtain ⟨S, msg, rid, I, v, k, k', o, z, b, p, a₁, a₂, a₃, a₄⟩ : Marked g W.log q := by
    refine (List.mem_append.1 m).elim (fun m => ?_) (h.2 q)
    obtain ⟨s, t, rid, view, live, k, held, told, mk⟩ := rule _ q m
    obtain ⟨msg, I, v, k₁, k₂, o, z, b, a₁, a₂, a₃, a₄⟩ := h.1.told q.1 q.2.1 t rid view live (by unfold runs; rw [held]; exact told)
    exact ⟨_, msg, rid, I, v, k₁, k₂, o, z, b, _, a₁, a₂, a₃, a₄ _ _ mk⟩
  exact ⟨S, msg, rid, I, v, k, k', o, z, b, p, pub ▸ sub a₁, sub a₂, stable _ _ _ a₃, pub ▸ a₄⟩
theorem alive_of {test κ x y} : ∀ q ∈ AfterKeygen.entries F test κ core x y, Alive core q := fun q m => by
  unfold AfterKeygen.entries at m
  split at m
  swap; · cases m
  next i _ _ _ _ =>
  cases held : (core i).held <;> rw [held] at m
  · cases m
  dsimp only [Option.elim] at m
  split at m
  swap; · cases m
  next told =>
  obtain ⟨b, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, mk, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, -, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m
  cases m
  exact ⟨_, _, _, _, _, k, held, told, mk⟩
theorem alive_dealt {x y} : ∀ q ∈ Release.entries F core x y, Alive core q := fun q m => by
  unfold Release.entries at m
  split at m
  swap; · cases m
  next i _ _ _ _ =>
  cases held : (core i).held <;> rw [held] at m
  · cases m
  dsimp only [Option.elim] at m
  split at m
  swap; · cases m
  next told =>
  obtain ⟨b, -, m⟩ := List.mem_filterMap.1 m
  obtain ⟨k, mk, m⟩ := Option.bind_eq_some_iff.1 m
  obtain ⟨v, -, m⟩ := Option.bind_eq_some_iff.1 m
  split_ifs at m
  cases m
  exact ⟨_, _, _, _, _, k, held, told, mk⟩
theorem Whole.serve {W : Conf F} (h : Whole g W l) (p : Reshare.Control.Player F α) :
    Sure g (p.serve (Reshare.Control.host F) (W, l)) fun r => Whole g r.2.1 r.2.2 ∧ Stable W.log r.2.1.log := by
  induction p generalizing W l with
  | ret a => exact ⟨h, fun _ _ _ => id⟩
  | draw _ k ih => exact fun b _ => ih b h
  | ask x k ih => exact sure_bind.2 (sure_map.2 ((h.move x (e := Release.entries F (fun s => (W.state s).1) x) fun _ => alive_dealt).mono fun r u =>
      Sure.mono (ih r.1 u.1) fun _ v => And.intro v.1 fun _ _ _ e => v.2 _ _ _ (u.2 _ _ _ e)))

/-! ## The excused points -/
/-- The empty record excuses nothing. -/
theorem pickedVal_nil (g msg h) : pickedVal g [] w msg h = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun z m => ?_
  have := pointsVal_mono (P' := fun _ _ _ _ => False) (fun c r o a ⟨_, _, ⟨_, _, _, _, _, all⟩, least⟩ =>
    let ⟨_, _, _, m⟩ := all c least.1.1 least.1.2; List.not_mem_nil m) m
  obtain ⟨_, a, b⟩ := List.mem_flatten.1 this
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 a
  unfold eventPoints at b
  split at b
  swap; · cases b
  next c run _ _ _ =>
  rcases q : requestOf w c run with _ | ⟨r, rid⟩ <;> rw [q] at b
  · cases b
  cases q' : bodiesOf w c rid <;> simp [q'] at b
/-- If a message counts as signed under a protected key, some point is excused. -/
theorem picks_some (h : Traced g w core) (marks : ∀ e ∈ l, Marked g w e) {f : Forgery (types L kem.EK)}
    (safe : (model F).Protects w true f.origin) (signed : ¬ Release.Unsigned F l w f) : pickedVal (inner g) l w f.msg f.origin ≠ [] := by
  have reach {a} (u : (model F).Line w true f.origin a) : (model F).Reach w true f.origin a := by
    induction u with
    | first => exact .first
    | next _ s _ _ ih => exact .next ih s
  simp only [Release.Unsigned, Model.New, not_forall, not_not] at signed
  obtain ⟨⟨view, o, v'⟩, z, _, line, q, ⟨rfl, msg⟩, enough, all, -⟩ := signed
  have named {c} (u : Released l w (view, o, v') z c q) : ∃ run S m rid I v k k' x n, Sum.inl (Command.sign q) = asked w.pub.1.pk c S m rid I ∧
      c.2 ∈ S ∧ I.Nonempty ∧ Event.step (S := scheme F) c run (asked w.pub.1.pk c S m rid I) (Sum.inl (Output.openers v k k')) n ∈ w.events ∧
      Event.step (S := scheme F) c run (.inr (.inl (Input.openers o))) (Sum.inl (Output.valueShares x)) [] ∈ w.events := by
    obtain ⟨⟨-, run, x, -, began, ⟨_, _, _, ev, note⟩, second, -⟩, -⟩ := u
    obtain ⟨v, k, k', rfl⟩ := release_opens (h.noted _ _ _ _ _ ev ▸ note)
    obtain ⟨S, m, rid, I, rfl, a, b, -⟩ := h.first _ _ _ _ _ _ _ ev
    exact ⟨run, S, m, rid, I, v, k, k', x, _, congrArg Sum.inl (h.once _ _ _ _ began ⟨_, _, ev⟩), a, b, ev, second⟩
  obtain ⟨c, did, hon⟩ : ∃ c, Released l w (view, o, v') z c q ∧ (model F).Honest w q.share c := by_contra fun no =>
    ((safe.2 _ (reach line)).trans_le (enough.trans (card_le_card fun c m => mem_filter.2 ((mem_filter.1 m).imp_right fun u =>
      u.elim (fun d hon => no ⟨c, d, hon⟩) id)))).false
  obtain ⟨-, S, _, _, _, -, -, -, -, -, e, inside, -⟩ := named did
  have signers : q.signers = S.image (c.1, ·) := congrArg (·.signers) (Command.sign.inj (Sum.inl.inj e))
  have place (j) (m : j ∈ q.signers) : j.1 = c.1 := by obtain ⟨_, -, rfl⟩ := mem_image.1 (signers ▸ m); rfl
  obtain ⟨c₀, hon₀, least⟩ := Set.exists_min_image {j | j ∈ q.signers ∧ (model F).Honest w q.share j} (·.2) (Set.toFinite _)
    ⟨c, signers ▸ mem_image_of_mem _ inside, hon⟩
  obtain ⟨run, _, _, rid, I, _, _, _, x, _, e₀, -, ⟨a, some⟩, first, second⟩ := named (all c₀ hon₀.1 hon₀.2)
  obtain ⟨-, run', began, entry⟩ := all c₀ hon₀.1 hon₀.2
  obtain ⟨S', m', _, _, _, _, _, o', _, b, _, a₁, a₂, a₃, a₄⟩ := marks _ entry
  have e' := h.once _ _ _ _ began ⟨_, _, a₁⟩
  cases asked_inj (e₀.symm.trans (congrArg Sum.inl e'))
  obtain rfl : run = run' := h.alone _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ first a₁ a some some
  cases (h.second _ _ _ _ _ second).2.2 _ _ _ a₂
  obtain rfl := Command.sign.inj e'
  obtain ⟨y, point, -⟩ := point_of_pick _ a₄
  refine List.ne_nil_of_mem (mem_points (z := y) h.once began rfl second a₃ ⟨line, msg, ⟨view, v', z, rfl, enough, all⟩, hon₀,
    fun j u => ⟨((place _ hon₀.1).trans (place j u.1).symm).le, least j u⟩⟩ ?_)
  rw [← msg, image_image]
  exact (congrArg (Graupel.Release.Marks.Up.pointVal _ _ _ · rid b o _) image_id').trans point
end Graupel.Reshare.Strong.Control
