import Graupel.Adaptive.Keygen.Statement.SessionsKeyed
import Graupel.Adaptive.Keygen.Proof.RoundsKeyed.Top
import Graupel.Adaptive.Keygen.Proof.Whole.Via
/-! # Many sessions under keys: the order that the moves keep -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs)
open Net (Seat Base)
open Rounds (Nonces)
open ManyRounds (Among Halls halls fell placed)
open Entire (Early across own_moves own_tested early_moves)
open _root_.Graupel.Adaptive.Keygen.One (fallen_corrupt)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} {m : ℕ} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {n Q : ℕ} (K : RoundsKeyed.Keys m)
  (C : Finset Party)

/-! ## The sessions -/
def Quiet : Among T (joint J m) F ⊕ Rounds.Below (joint J m) → Prop
  | .inl (.within _ y) => (∀ i, y ≠ .fall i) → Mild K C y | .inl (.fall _) => False | .inl _ => True | .inr z => Calm (T := T) (F := F) K C (.inr z)
def Ordered (v : Halls (N := N) (ManyRounds.Stage T (joint J m) F)) : Prop := C = v.2.1.toFinset ∧ ∀ y ∈ v.2.2, Settled K C y.2
variable {K C}
theorem fallen_new (L : List Party) : fallen T N F (ManyRounds.fresh T (joint J m) F L).2.2.2.1 = L.toFinset := by
  ext j; simp [One.mem_fallen, ManyRounds.fresh, Log.Corrupt]
theorem settled_fresh (L : List Party) : Settled K L.toFinset (ManyRounds.fresh T (joint J m) F L) :=
  ⟨fun _ => rfl, fun _ => ⟨notMem_empty _, fun _ => (if_neg (notMem_empty _)).mpr (by rfl)⟩, (fallen_new L).symm⟩
theorem settled_seated {v : ManyRounds.Stage T (joint J m) F} (t : Settled K C v) (L j x) : Settled K C (ManyRounds.seated L j x v) := by
  unfold ManyRounds.seated; split_ifs
  · refine ⟨fun i => ?_, t.2⟩
    dsimp only
    by_cases q : i = j
    · rw [q, update_self]; exact t.1 j
    · rw [update_of_ne q]; exact t.1 i
  · exact t
theorem keeps_halls (y) (g : Quiet K C (.inl y)) {v} (t : Ordered K C v) : Keyed.Keeps (Tidied K) (fun r => Ordered K C r.2)
    (halls T (joint J m) loads F Q none y v) := by
  obtain ⟨a, L, l⟩ := v
  obtain ⟨rfl, all⟩ := t
  cases y with
  | within s x =>
    refine .ite (fun q => (keeps_later (settled_fresh L) x (g (by rintro i rfl; exact q))).map fun _ _ => ⟨rfl, all⟩) fun _ => ?_
    rcases e : (l.lookup s).filter _ with _ | v
    · exact ⟨rfl, all⟩
    have mem : (s, v) ∈ l := by
      obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.1 (Option.filter_eq_some_iff.1 e).1
      simp
    refine (keeps_later (all _ mem) x (g (by rintro i rfl; exact @of_decide_eq_true _ (propDecidable _) (Option.filter_eq_some_iff.1 e).2))).map fun r q => ⟨rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    split_ifs; exacts [q, all z hz]
  | fall => exact g.elim
  | name => exact ⟨rfl, all⟩
  | seat s j x =>
    refine ⟨rfl, fun y hy => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have : Settled K L.toFinset z.2 := by
      split_ifs at hz
      · rcases List.mem_append.1 hz with q | q
        exacts [all z q, List.mem_singleton.1 q ▸ settled_fresh L]
      · exact all z hz
    split_ifs <;> first | exact this | exact settled_seated this ..
theorem ordered_fall {a L l i} (t : Ordered K C ((a, L, l) : Halls (N := N) (ManyRounds.Stage T (joint J m) F))) :
    Ordered K (insert i C) ((a, i :: L, l.map fun y => (y.1, fell i y.2)) : Halls (N := N) (ManyRounds.Stage T (joint J m) F)) := by
  refine ⟨by rw [t.1]; simp, fun y hy => ?_⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  have := t.2 z hz
  exact ⟨this.1, this.2.1, (congrArg (insert i) this.2.2).trans (fallen_corrupt _ i).symm⟩

/-! ## A run ends after a reply -/
def Sends {G : Moulin.Engine.Setup} {α : Type} : Moulin.Engine.PartyProg G α → Prop
  | .ret _ => False | .coin _ k => ∀ i, Sends (k i) | .ask (.draw _) k => ∀ z, Sends (k z) | .ask (.send _) _ => True
theorem Sends.bind {G : Moulin.Engine.Setup} {α β : Type} (p : Moulin.Engine.PartyProg G α) {f : α → Moulin.Engine.PartyProg G β}
    (h : ∀ a, Sends (f a)) : Sends (p >>= f) := by
  induction p with
  | ret a => exact h a
  | coin k g ih => exact ih
  | ask x g ih => cases x; exacts [ih, trivial]
theorem Sends.sent {G : Moulin.Engine.Setup} {α : Type} {p : Moulin.Engine.PartyProg G α} (h : Sends p) (c) :
    ∀ y ∈ (Net.advance p c).support, y.1.isRight := by
  induction p generalizing c with
  | ret a => exact h.elim
  | coin k g ih => intro y hy; obtain ⟨i, -, q⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih i (h i) _ y q
  | ask x g ih =>
    cases x with
    | draw l => intro y hy; obtain ⟨z, -, q⟩ := (PMF.mem_support_bind_iff ..).1 hy; exact ih _ (h _) _ y q
    | send a => intro y hy; rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl
theorem begun {s : Crs (Base N)} {j i w y} (h : y ∈ (Net.begin N s j i w).support) :
    ∃ a : Net.Run N, y.2.runs = update w.runs j ((w.runs j).set i a) ∧ a.kept = none := by
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have := Sends.sent (by rw [Moulin.Engine.run_lift_bind]; exact Sends.bind _ fun _ => trivial) _ x hx
  rcases x with ⟨_ | ⟨y, k⟩, t⟩
  · cases this
  · exact ⟨_, rfl, rfl⟩
def Ended (w : Net.World N) : Prop := ∀ j, ∀ a ∈ w.runs j, a.kept.isSome → a.dg ≠ []
theorem Ended.set {w w' : Net.World N} (h : Ended w) {j i a} (e : w'.runs = update w.runs j ((w.runs j).set i a))
    (q : a.kept.isSome → a.dg ≠ []) : Ended w' := fun j' a' l => by
  rw [e] at l
  by_cases c : j' = j
  · subst c; rw [update_self] at l
    rcases List.mem_or_eq_of_mem_set l with l | rfl
    exacts [h _ _ l, q]
  · rw [update_of_ne c] at l; exact h _ _ l

/-! ## The record of names -/
def Nonced (f : Rounds.Front (joint J m)) : Prop := (∀ j i ns, (f.lines j i).nonces = some ns → ns j = .inl i) ∧ Ended f.world
theorem Nonced.put {f : Rounds.Front (joint J m)} (h : Nonced f) {w} (ended : Ended w) (j i) {l : Rounds.Line (joint J m)}
    (e : ∀ ns ∈ l.nonces, ns j = .inl i) : Nonced (f.put w j i l) := by
  refine ⟨fun j' i' ns q => ?_, ended⟩
  simp only [Rounds.Front.put] at q
  by_cases a : j' = j
  · subst a; rw [update_self] at q
    by_cases b : i' = i
    · subst b; rw [update_self] at q; exact e ns q
    · rw [update_of_ne b] at q; exact h.1 _ _ _ q
  · rw [update_of_ne a] at q; exact h.1 _ _ _ q
theorem stays_nonced (s : Crs (Base N)) {x} (e : Early x) {f} (h : Nonced f) :
    Stays (fun _ => True) (fun r => Nonced r.2) (Rounds.moves n (Rounds.own T (joint J m) F s) C x f) := by
  have any {α X : Type} {R : X → Type} (p : Prog X R α) : Stays (fun _ => True) (fun _ => True) p := stays (Keyed.keeps_all p)
  cases x with
  | late | pass => exact e.elim
  | start j =>
    refine .ite (fun _ => h) fun _ z hz => ?_
    obtain ⟨a, runs, kept⟩ := begun hz
    refine h.put (Ended.set (w := f.world.fresh j) (fun j' a' l => ?_) runs (by simp [kept])) _ _ (h.1 j _)
    simp only [Net.World.fresh] at l
    by_cases c : j' = j
    · subst c; rw [update_self] at l
      rcases List.mem_append.1 l with l | l
      exacts [h.2 _ _ l, by rw [List.mem_singleton.1 l]; nofun]
    · rw [update_of_ne c] at l; exact h.2 _ _ l
  | «begin» j i ns =>
    refine .ite (fun _ => h) fun q => (any _).bind fun _ _ => (any _).bind fun _ _ => (any _).bind fun _ _ => h.put h.2 _ _ ?_
    rintro _ ⟨⟩; by_contra c; exact q (.inr (.inr (.inl c)))
  | reply j i r x t names =>
    simp only [Rounds.moves]
    rcases run : (f.world.runs j)[i]? with _ | a
    · exact h
    rcases wait : a.wait with _ | y
    · simp only [Option.bind_some, wait]; exact h
    rcases nonces : (f.lines j i).nonces with _ | ns
    · simp only [Option.bind_some, wait]; exact h
    simp only [Option.bind_some, wait, Option.map_some, Option.elim_some]
    refine .ite (fun _ => h) fun _ => (any _).bind fun _ _ => .ite (fun _ => h) fun _ => (any _).bind fun o _ => ?_
    cases o
    · exact h
    intro z hz
    obtain ⟨a', runs, dg, -⟩ := settled hz
    have ended : Ended z.2 := h.2.set runs fun _ => dg ▸ nofun
    show Stays _ _ (Rounds.emit _ _ _ _ _ _ _ z)
    exact (any _).bind fun _ _ => (any _).bind fun _ _ => h.put ended _ _ fun _ q => h.1 j i _ (nonces.trans q)
  | hash => exact (any _).map fun _ _ => h
  | look | opening => exact .ite (fun _ => (any _).map fun _ _ => h) fun _ => h
  | tape => exact h
theorem Stays.both {X α : Type} {R : X → Type} {G : X → Prop} {P P' : α → Prop} {p : Prog X R α} (h : Stays G P p)
    (h' : Stays (fun _ => True) P' p) : Stays G (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b q => ih b (h b q) (h' b q)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) (h'.2 r)⟩
variable (K C) in
/-- The names on which parties went on are those of the record, and the record keeps them. -/
def Gone (b : Book (N := N) m) (went : Party → Nonces N → Option (Rounds.Line (joint J m) × Net.Digest N)) : Prop :=
  ∀ p s y, went p s = some y → Sound K C p y.1.names ∧ ∃ l : p.val < N, ∃ i, s ⟨p, l⟩ = .inl i ∧ b.named ⟨p, l⟩ i = some y.1.names
variable (K C) in
structure Bound (b : Book (N := N) m) (u : ManyRounds.Desk (joint J m)) : Prop where
  (tied : Tied K C b u.front) (nonced : Nonced u.front) (gone : Gone K C b u.went) (fallen : u.fallen = C)
theorem Gone.holding {b : Book (N := N) m} {went} (h : Gone (J := J) K C b went) {p s y} (e : went p s = some y) : SessionsKeyed.holding b s p = y.1.names := by
  obtain ⟨-, l, i, a, q⟩ := h p s y e
  simp [SessionsKeyed.holding, l, a, q]
theorem Gone.named {b : Book (N := N) m} {went} (h : Gone (J := J) K C b went) {j i} (new : b.named j i = none) (x) :
    Gone K C { b with named := update b.named j (update (b.named j) i x) } went := fun p s y e => by
  obtain ⟨u, l, i', a, q⟩ := h p s y e
  refine ⟨u, l, i', a, ?_⟩
  dsimp only
  by_cases c : (⟨p, l⟩ : Seat N) = j
  · subst c; rw [update_self, update_of_ne, q]; rintro rfl; rw [new] at q; cases q
  · rwa [update_of_ne c]
variable {b : Book (N := N) m} {u : ManyRounds.Desk (joint J m)} (h : Bound K C b u) (s : Crs (Base N))
omit h in
theorem quiet_across {α : Type} {P : α → Prop} {p} (a : Stays (Calm (T := T) (J := J) (F := F) K C) P p) :
    Stays (Quiet K C) P (p.via (across T (joint J m) F)) := a.via fun x g => by
  cases x; exacts [trivial, ⟨g, fun _ => trivial⟩]
include h
theorem quiet_early {x} (e : Early x) (f : x.Ans T _ F → Book (N := N) m) (keep : ∀ r, Gone K C (f r) u.went)
    (a : Stays (Calm K C) (fun r => Tied K C (f r.1) r.2) (Rounds.moves n (Rounds.own T (joint J m) F s) C x u.front)) :
    Stays (Quiet K C) (fun r => ∃ y, r.1 = some y ∧ Bound K C (f y) r.2) (ManyRounds.ownMoves T (joint J m) F n s (.early x) u) := by
  rw [ManyRounds.ownMoves, early_moves _ _ _ e, h.fallen, own_moves s e]
  exact (quiet_across (Stays.both a (stays_nonced s e h.nonced))).map fun r q => ⟨_, rfl, q.1, q.2, keep _, rfl⟩
theorem quiet_order (a i x y z) : Stays (Quiet K C) (fun r => Bound K C b r.2) (ManyRounds.ownMoves T (joint J m) F n s
    (.within a (.order i (.begin x y z fun j => if (SessionsKeyed.holding b a i j).isRight then 1 else 0))) u) := by
  simp only [ManyRounds.ownMoves, ManyRounds.moves]
  rcases went : u.went i a with _ | l
  · exact h
  · exact ⟨fun _ hi => h.gone.holding went ▸ (h.gone i a l went).1.fits hi, fun _ => h⟩
theorem quiet_pass (hN : N ≤ 128) (j i t) : Stays (Quiet K C) (fun r => Bound K C b r.2) (ManyRounds.ownMoves T (joint J m) F n s (.pass j i t) u) := by
  simp only [ManyRounds.ownMoves, ManyRounds.moves]
  rcases run : (u.front.world.runs j)[i]? with _ | a
  · exact h
  rcases kept : a.kept with _ | k
  · simp only [Option.bind_some, kept]; exact h
  rcases nonces : (u.front.lines j i).nonces with _ | ns
  · simp only [Option.bind_some, kept]; exact h
  simp only [Option.bind_some, kept, Option.map_some, Option.elim_some]
  refine .ite (fun _ => h) fun _ => Stays.bind (P := fun _ => True) ?_ fun _ _ => .ite (fun _ => h) fun _ => ⟨trivial, fun _ => ?_⟩
  · rw [own_tested, h.fallen]; exact quiet_across (stays_tested s (h.tied.sound _ _) ..)
  refine ⟨h.tied, h.nonced, fun p a' y l => ?_, h.fallen⟩
  dsimp only at l
  by_cases q : p = j.party ∧ a' = ns
  · obtain ⟨rfl, rfl⟩ := q
    rw [update_self, update_self] at l; cases l
    have val : (Seat.party j).val = j.val := Nat.mod_eq_of_lt (j.2.trans_le hN)
    have same : (⟨Seat.party j, val ▸ j.2⟩ : Seat N) = j := Fin.ext val
    have names := (h.tied.names j i).resolve_right (by rintro ⟨_, q, -, q'⟩; rw [run] at q; cases q; simp [kept] at q')
    obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (h.tied.alive j i a run (h.nonced.2 j a (List.mem_of_getElem? run) (by simp [kept])) (by simp [kept]))
    refine ⟨h.tied.sound j i, val ▸ j.2, i, ?_⟩
    rw [e] at names
    rw [same, e]
    exact ⟨h.nonced.1 j i _ nonces, congrArg some names⟩
  · refine h.gone p a' y ?_
    by_cases c : p = j.party
    · subst c; rwa [update_self, update_of_ne fun c => q ⟨rfl, c⟩] at l
    · rwa [update_of_ne c] at l
end Graupel.Adaptive.Keygen.RoundsKeyed.Sessions
