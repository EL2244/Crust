import Graupel.Adaptive.Keygen.Proof.RoundsBack.Carries.Store
import Graupel.Keygen.Links.Proof.Rates
import Graupel.Keygen.Links.Proof.Sim.Frame
/-! # The pads carry the move: where a step reads the rows of its party -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Common.Channels (Only)
open Graupel.Keygen.Whole (Padded Public Stream View)
open Graupel.Keygen.Links (Tools Peer Steps Seat Order Message prim among Views)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Wire (Vault)
open Wire.Laying (only_each)
open Back.Gather (Low known lift)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {α : Type}

/-! ## Code that reads no pad, makes no link and no commitment -/
def Bare : Wire.Laying.Asked Λ → Prop | .inr (.pad ..) | .inr (.vow ..) | .inr (.link ..) => False | _ => True
theorem only_mono {Q : Type} {R : Q → Type} {G G' : Q → Prop} {p : Prog Q R α} (hp : Only G p) (e : ∀ x, G x → G' x) : Only G' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨e x hp.1, fun b => ih b (hp.2 b)⟩
theorem Bare.padless (x : Wire.Laying.Asked Λ) (u : Bare x) : Padless x := by
  rcases x with x | x; · trivial
  cases x <;> first | exact u.elim | trivial
theorem Bare.quiet (S) (x : Wire.Laying.Asked Λ) (u : Bare x) : Quiet S x := by
  rcases x with x | x; · trivial
  cases x <;> first | exact u.elim | trivial
theorem bare_prim {x : Keygen.Links.Prim Λ} (u : Bare (.inr x)) : Only Bare (prim x) := ⟨u, fun _ => trivial⟩
theorem bare_among {β : Type} [Zero β] {p : Party → Prop} {f : Party → Steps Λ β} (u : ∀ j, Only Bare (f j)) : Only Bare (among p f) :=
  only_each fun j => by split_ifs; exacts [u j, trivial]
theorem bare_tags (s : Seat Λ) (x) : Only Bare (s.tagsTo N x) := bare_among fun _ => bare_prim trivial
theorem bare_tested (s : Seat Λ) (x t) : Only Bare (s.tested N x t) :=
  .map _ (only_each fun j => by split_ifs; exacts [.map _ (bare_prim trivial), trivial])
theorem bare_hear (s : Seat Λ) (t p) : Only Bare (s.hear N t p) := by
  cases p <;> first | trivial | exact bare_tested .. | exact .map _ (bare_tested ..) | skip
  exact (bare_tested ..).bind fun _ => (only_each fun j => by split_ifs; exacts [.map _ (bare_prim trivial), trivial]).bind fun _ => trivial
theorem bare_gather (s : Seat Λ) : Only Bare (s.gather T N) := .map _ (bare_among fun j => by split_ifs <;> exact bare_prim trivial)
theorem bare_store (s : Seat Λ) : Only Bare (s.store T N) := by
  refine Only.bind (bare_among fun _ => ?_) fun _ => Only.bind ?_ fun _ => Only.bind (bare_tags ..) fun _ => trivial <;>
    exact bare_prim trivial

/-! ## A message -/
def reheld (H : Keygen.Whole.Held) (y : Message × Seat Λ) : Message × Seat Λ := (y.1, { y.2 with held := H })
/-- The result keeps the party, the history and the view. -/
def Said (s : Seat Λ) (ι : ℕ) (y : Message × Seat Λ) : Prop := y.2.me = s.me ∧ y.2.round = ι ∧ y.2.hist = s.hist ∧ y.2.view = s.view
theorem speak_bare (s : Seat Λ) {ι : ℕ} (q : ι = 24 ∨ ι = 31) : ∃ p : Steps Λ (Message × Seat Λ), Only Bare p ∧ Leaves (Said s ι) p ∧
    ∀ H, Seat.speak T N { s with held := H } ι = reheld H <$> p := by
  refine ⟨s.speak T N ι, ?_, ?_, fun H => ?_⟩ <;> rcases q with rfl | rfl <;> simp only [Seat.speak]
  · split_ifs
    swap; · trivial
    refine Only.bind ?_ fun _ => Only.bind (bare_among fun _ => ?_) fun _ => Only.bind (bare_among fun _ => ?_) fun _ => trivial <;>
      exact bare_prim trivial
  · refine Only.bind ?_ fun _ => Only.bind (bare_tags ..) fun _ => trivial
    exact bare_prim trivial
  · split_ifs
    exacts [Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ =>
      Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩]
  · exact Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
  · split_ifs
    · simp only [_root_.map_bind, map_pure]; rfl
    · rfl
  · simp only [_root_.map_bind, map_pure]; rfl
theorem speak_vow (s : Seat Λ) : ∃ f : Keygen.Links.Vow → Steps Λ (Message × Seat Λ), (∀ c, Only Bare (f c) ∧ Leaves (Said s 30) (f c)) ∧
    ∀ H, Seat.speak T N { s with held := H } 30 =
      prim (.vow s.me s.hist (Seat.share T { s with held := H } 31)) >>= fun c => reheld H <$> f c :=
  ⟨fun c => do pure ({ vow := c, tags := ← s.tagsTo N (.vow c) }, { s with round := 30, vow := c }),
    fun _ => ⟨(bare_tags ..).bind fun _ => trivial, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
    fun H => by simp only [Seat.speak, _root_.map_bind, map_pure]; rfl⟩
theorem speak_pad (s : Seat Λ) {ι : ℕ} (q : ι ∈ [23, 25, 26, 27, 28, 29]) : ∃ f : Padded → Steps Λ (Message × Seat Λ),
    (∀ c, Only Bare (f c) ∧ Leaves (Said s ι) (f c)) ∧ ∀ H, Seat.speak T N { s with held := H } ι =
      prim (.pad s.me ι s.hist (Seat.share T { s with held := H } ι)) >>= fun c => reheld H <$> f c := by
  let u (c : Padded) := Keygen.Links.used ι c
  simp only [List.mem_cons, List.not_mem_nil, or_false] at q
  have plain (m : Padded → Message) (e : ∀ H, Seat.speak T N { s with held := H } ι =
      prim (.pad s.me ι s.hist (Seat.share T { s with held := H } ι)) >>= fun c => pure (m c, { s with round := ι, held := H })) :
      ∃ f : Padded → Steps Λ (Message × Seat Λ), (∀ c, Only Bare (f c) ∧ Leaves (Said s ι) (f c)) ∧ ∀ H, Seat.speak T N { s with held := H } ι =
        prim (.pad s.me ι s.hist (Seat.share T { s with held := H } ι)) >>= fun c => reheld H <$> f c :=
    ⟨fun c => pure (m c, { s with round := ι }), fun _ => ⟨trivial, rfl, rfl, rfl, rfl⟩, e⟩
  rcases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact plain (fun c => { padded := u c }) fun _ => rfl
  · exact plain (fun c => { padded := u c }) fun _ => rfl
  · exact plain (fun c => { padded := u c, shown := if s.me.val < T then s.draw.projected s.view.bits else 0 }) fun _ => rfl
  · exact plain (fun c => { padded := u c }) fun _ => rfl
  · exact ⟨fun c => do pure ({ padded := u c, tags := ← s.tagsTo N .weights }, { s with round := 28 }),
      fun _ => ⟨(bare_tags ..).bind fun _ => trivial, Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩,
      fun H => by simp only [Seat.speak, _root_.map_bind, map_pure, bind_map_left]; rfl⟩
  · exact plain (fun c => { padded := u c, list := s.view.list s.points }) fun _ => rfl

/-! ## A step up to its message -/
abbrev Result (Λ : Tools) := Option Message × Option Secrets × Seat Λ
variable (T N loads) in
/-- After the tests on the reply p, with the points y and the view v. -/
def last (a : Seat Λ) (p : Keygen.Links.Part) (sealed : Party → Keygen.Whole.Point) (y : Keygen.Whole.Point) (v : View) :
    Steps Λ (Result Λ ⊕ Seat Λ × ℕ) := let s := Seat.after { a with points := y } p sealed v
  if ¬ Seat.Passes T N loads { a with points := y } v a.round then pure (.inl (none, none, { a with round := 0 })) else
  if a.round = 31 then (fun z => .inl (some z.1, some z.2, { s with round := 32 })) <$> s.store T N else pure (.inr (s, a.round + 1))
variable (T N loads) in
/-- The result, or the state and the round in which the party speaks. -/
def before (a : Seat Λ) : Order Λ → Steps Λ (Result Λ ⊕ Seat Λ × ℕ)
  | .begin name past names keys => if a.round ≠ 22 then pure (.inl (none, none, a)) else prim (.link a.me names keys) >>= fun _ =>
      (fun f => .inr ({ a with hist := (name, past.map .inl), draw := f }, 23)) <$>
        if a.me.val < T then Keygen.Links.masks <$> prim (.masks a.me name) else pure a.draw
  | .reply p sealed tags => (a.view.take a.round ((p.cut N).reply 0 0 0 0 0)).elim (pure (.inl (none, none, a))) fun next =>
      a.hear N tags (p.cut N) >>= fun ok => if ¬ ok then pure (.inl (none, none, { a with round := 0 })) else
        (if a.round = 28 then a.gather T N else pure a.points) >>= fun y =>
          (next.via fun z => (.ask (.inl z) .ret : Steps Λ _)) >>= last T N loads a (p.cut N) sealed y
variable (T N) in
def after (H : Keygen.Whole.Held) : Result Λ ⊕ Seat Λ × ℕ → Steps Λ (Result Λ)
  | .inl y => pure (y.1, y.2.1, { y.2.2 with held := H })
  | .inr (s, ι) => (fun y => (some y.1, none, y.2)) <$> Seat.speak T N { s with held := H } ι
theorem finish_eq (a : Seat Λ) (H p sealed y v) :
    Keygen.Links.Counts.finish T N loads { a with held := H } y p sealed v = last T N loads a p sealed y v >>= after T N H := by
  unfold Keygen.Links.Counts.finish last
  dsimp only
  have same : Seat.Passes T N loads { a with held := H, points := y } v a.round = Seat.Passes T N loads { a with points := y } v a.round := by
    generalize a.round = ι; unfold Seat.Passes; split <;> rfl
  simp only [same]
  split_ifs
  · rw [bind_map_left]; rfl
  · rfl
  · rfl
theorem step_eq (a : Seat Λ) (H r) : Seat.step T N loads { a with held := H } r = before T N loads a r >>= after T N H := by
  rcases r with ⟨name, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · simp only [Seat.step, before]
    split_ifs <;> rfl
  rw [before]
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none (s := { a with held := H }) _ _ q]; rfl
  rw [step_some (s := { a with held := H }) _ _ q, Option.elim_some, LawfulMonad.bind_assoc]
  refine congrArg₂ _ (by cases p <;> rfl) (funext fun ok => ?_)
  split_ifs
  on_goal 3 => rfl
  all_goals
    rw [LawfulMonad.bind_assoc]
    refine congrArg _ (funext fun y => ?_)
    rw [LawfulMonad.bind_assoc]
    exact congrArg _ (funext fun w => finish_eq ..)
theorem bare_last (a : Seat Λ) (p sealed y v) : Only Bare (last T N loads a p sealed y v) := by
  unfold last; dsimp only; split_ifs
  exacts [.map _ (bare_store _), trivial, trivial]
theorem bare_views (p : Keygen.Whole.Code α) : Only Bare (p.via fun z => (.ask (.inl z) .ret : Steps Λ _)) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨trivial, ih⟩
theorem before_reply (a : Seat Λ) (p sealed tags) : Only Bare (before T N loads a (.reply p sealed tags)) := by
  rw [before]
  cases a.view.take a.round ((p.cut N).reply 0 0 0 0 0)
  · trivial
  refine (bare_hear ..).bind fun ok => ?_
  split_ifs
  exacts [(bare_gather _).bind fun _ => (bare_views _).bind fun _ => bare_last .., (bare_views _).bind fun _ => bare_last .., trivial]
theorem before_padless (a : Seat Λ) (r) : Only Padless (before T N loads a r) := by
  rcases r with ⟨name, past, names, keys⟩ | ⟨p, sealed, tags⟩
  · rw [before]; split_ifs
    exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ⟨trivial, fun _ => trivial⟩]
  · exact only_mono (before_reply ..) Bare.padless
end Graupel.Adaptive.Keygen.RoundsBack.Carry
