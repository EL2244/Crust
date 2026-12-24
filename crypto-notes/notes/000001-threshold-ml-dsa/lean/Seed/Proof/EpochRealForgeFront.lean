import Seed.Proof.EpochRealBase
import Seed.Proof.EpochRealForgeExec
import Seed.Proof.PhaseMove
/-! # What the outer layer reads from the session, and what it keeps true in the phase -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset
variable {F S U V P Pr K G Col : Type} [Field F] {p : Setup F S U V P} {A : Kinds} {k : ℕ}
  {w : Frame p Pr A K G Col k} [Fintype Pr]
/-- Tested tails are safe, and each process of a corrupt party is exposed for tails or has erased them. -/
def Book.Sound (b : w.Book) : Prop := ((∀ y ∈ b.seedTests, Safe b y.1 (p.row y.2) false) ∧
  ∀ y ∈ b.tailTests, Safe b y.1 y.2 true) ∧
  ∀ π, p.party (w.attempt π) (w.point π) ∈ b.corrupt → π ∈ b.exposedTail ∨ π ∈ b.cleared
def Book.Grows (b b' : w.Book) : Prop := b.exposedTail ⊆ b'.exposedTail ∧ b.cleared ⊆ b'.cleared ∧
  b.tailTests ⊆ b'.tailTests ∧ ∀ π ∈ b'.exposedTail, π ∈ b.exposedTail ∨ π ∉ b.cleared
theorem Book.Grows.refl (b : w.Book) : b.Grows b := ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ => .inl⟩
theorem Book.Grows.trans {a b c : w.Book} (h : a.Grows b) (g : b.Grows c) : a.Grows c :=
  ⟨h.1.trans g.1, h.2.1.trans g.2.1, h.2.2.1.trans g.2.2.1,
    fun π x => (g.2.2.2 π x).elim (h.2.2.2 π) fun y => .inr fun z => y (h.2.1 z)⟩
theorem Book.grows_step (b : w.Book) (x : w.Call) : b.Grows (b.step Safe x) := by
  unfold Book.step
  split_ifs
  · cases x with
    | corrupt a =>
      exact ⟨subset_union_left, Subset.rfl, Subset.rfl, fun π h => (mem_union.1 h).imp_right fun g =>
        mem_compl.1 (mem_filter.1 g).1⟩
    | erase π all =>
      refine ⟨Subset.rfl, ?_, Subset.rfl, fun _ => .inl⟩
      simp only [Book.move]
      split_ifs <;> simp
    | tail r v => simp only [Book.move]; split_ifs <;> exact .refl _
    | testTail r v =>
      simp only [Book.move]
      split_ifs
      · exact .refl _
      · exact ⟨Subset.rfl, Subset.rfl, subset_insert _ _, fun _ => .inl⟩
    | _ => exact .refl _
  · exact .refl _
theorem Book.Sound.step {b : w.Book} (h : b.Sound) (x : w.Call) : (b.step Safe x).Sound := by
  have g := b.grows_step x
  unfold Book.step at g ⊢
  split_ifs at g ⊢ with c
  swap
  · exact h
  refine ⟨c, fun π hπ => ?_⟩
  have old := fun a => (h.2 π a).imp (@g.1 π) (@g.2.1 π)
  cases x with
  | corrupt a =>
    rcases mem_insert.1 hπ with e | e
    · by_cases d : π ∈ b.cleared
      · exact .inr d
      · exact .inl (mem_union_right _ (mem_filter.2 ⟨mem_compl.2 d, e⟩))
    · exact old e
  | tail r v => simp only [Book.move] at hπ; split_ifs at hπ <;> exact old hπ
  | testTail r v => simp only [Book.move] at hπ; split_ifs at hπ <;> exact old hπ
  | _ => exact old hπ
theorem mem_bared {X : Finset Pr} {r : w.τ.Run} {j : F} : j ∈ w.exposedIn X r ↔ j ∈ p.committee r.1 ∧ ∃ x ∈ r.2 j,
    ¬ ∃ π ∉ X, w.attempt π = r.1 ∧ w.point π = j ∧ x = w.keys π := mem_filter
theorem mem_listed {α : Type} {s : S} {x : F → Option α} {j : F} :
    j ∈ dom (p := p) s x ↔ j ∈ p.committee s ∧ (x j).isSome := mem_filter
end Seed.Session.Frame

namespace Seed.EpochReal.World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Exec
open Session.Real (XCall XDraws xAnswer sState expand)
variable {w : World} {α β : Type} (seeds : Bool) (pk : w.Pr → w.VK) (ψ : w.Pr → w.Ss) (d : w.SeedDraws)
  (e : w.KeysDraws)
abbrev fr := Session.Real.withSecrets w.seed (expand d).1.1 (Session.Real.onSeeds w.kem)
abbrev ss (xs : List w.SeedCall) := sState (signing pk) w.kem (expand d) (xs.filterMap XCall.signed?)
abbrev bk (xs : List w.SeedCall) := (ss pk d xs).book
abbrev told (xs : List w.SeedCall) := Session.Real.said (xs.filterMap XCall.signed?)
variable {pk d}
theorem bk_cons (x : w.SeedCall) (xs) :
    bk pk d (x :: xs) = bk pk d xs ∨ ∃ c, bk pk d (x :: xs) = (bk pk d xs).step Session.Frame.Safe c := by
  cases x with
  | signed y =>
    change (Session.Real.sStep _ _ _ _ (ss pk d xs) y).book = _ ∨
      ∃ c, (Session.Real.sStep _ _ _ _ (ss pk d xs) y).book = _
    cases y with
    | kem u =>
      cases u with
      | game u =>
        simp only [Session.Real.sStep]
        split_ifs with hb
        · exact .inl rfl
        · cases u with
          | hash a => cases a <;> exact .inl rfl
          | round => exact absurd trivial hb
          | fix => exact absurd trivial hb
          | _ => first | exact .inl rfl | exact .inr ⟨_, rfl⟩
      | _ => exact .inl rfl
    | round π u sg c =>
      simp only [Session.Real.sStep]
      split <;> exact .inl rfl
    | fix t sg =>
      simp only [Session.Real.sStep]
      split_ifs <;> exact .inl rfl
    | _ => exact .inl rfl
  | _ => exact .inl rfl
theorem bk_sound (xs : List w.SeedCall) : (bk pk d xs).Sound := by
  induction xs with
  | nil => exact ⟨⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩,
      fun _ h => absurd h (notMem_empty _)⟩
  | cons x xs ih => rcases bk_cons (pk := pk) (d := d) x xs with h | ⟨c, h⟩ <;> rw [h]; exacts [ih, ih.step c]
theorem bk_grows {xs ys : List w.SeedCall} (h : ys <:+ xs) : (bk pk d ys).Grows (bk pk d xs) := by
  induction xs with
  | nil => rw [List.suffix_nil.1 h]; exact .refl _
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact .refl _
    · rcases bk_cons (pk := pk) (d := d) x xs with g | ⟨c, g⟩ <;> rw [g]
      exacts [ih h, (ih h).trans (Session.Frame.Book.grows_step _ c)]

variable (pk d) in
/-- σ' is σ after calls that only look. -/
def Still (σ σ' : w.State) : Prop := ss pk d σ'.1 = ss pk d σ.1 ∧ told σ'.1 = told σ.1 ∧ σ'.2 = σ.2 ∧ σ.1 <:+ σ'.1
theorem Still.refl (σ : w.State) : Still pk d σ σ := ⟨rfl, rfl, rfl, List.suffix_rfl⟩
theorem Still.trans {a b c : w.State} (h : Still pk d a b) (g : Still pk d b c) : Still pk d a c :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, h.2.2.2.trans g.2.2.2⟩
theorem exec_gather {Q σ : Type} {A : Q → Type} {h : (x : Q) → σ → A x × σ} {I : σ → Prop} {g : Zp → Prog Q A β}
    {v : Zp → β} (hg : ∀ j s, I s → (exec h (g j) s).1 = v j ∧ I (exec h (g j) s).2) (T : Finset Zp) (b : β) {s}
    (hs : I s) : (exec h (gather T b g) s).1 = (fun j => if j ∈ T then v j else b) ∧ I (exec h (gather T b g) s).2 := by
  obtain ⟨h1, h2⟩ := exec_mapM (h := h) (I := I) (g := fun j => (j, ·) <$> g j) (v := fun j => (j, v j))
    (fun j s i => by rw [exec_map]; exact ⟨by rw [(hg j s i).1], (hg j s i).2⟩) T.toList hs
  rw [gather, exec_map]
  refine ⟨funext fun j => ?_, h2⟩
  rw [h1]
  simp only [← mem_toList (s := T)]
  induction T.toList with
  | nil => rfl
  | cons i l ih =>
    by_cases c : i = j
    · simp [c]
    · simpa [c, Ne.symm c] using ih
theorem only_gather {Q : Type} {A : Q → Type} {P : Q → Prop} {g : Zp → Prog Q A β} (hg : ∀ j, Only P (g j))
    (T : Finset Zp) (b : β) : Only P (gather T b g) := (only_mapM (fun j => (hg j).map _) _).map _

variable (pk d) in
/-- The parties that are exposed for tails, those whose own process made its second erasure, and the corrupt ones. -/
abbrev bared (xs : List w.SeedCall) (r : w.Run) : Finset Zp := (fr d).exposedIn (bk pk d xs).exposedTail r
variable (pk d) in
def Erased (xs : List w.SeedCall) (r : w.Run) (j : Zp) : Prop := ∃ π ∈ (bk pk d xs).cleared,
  w.seed.attempt π = r.1 ∧ w.seed.point π = j ∧ r.2 j = some ((fr d).keys π)
local notation "H" => host seeds pk ψ d e
variable {seeds ψ e}
theorem exec_standing (r : w.Run) (σ : w.State) : (∀ j ∈ parties r, let a := (exec H (standing r) σ).1 j
    (a.1 ↔ j ∈ bared pk d σ.1 r) ∧ (a.2.1 ↔ Erased pk d σ.1 r j) ∧
      (a.2.2.1 ↔ w.p.party r.1 j ∈ (bk pk d σ.1).corrupt)) ∧ Still pk d σ (exec H (standing r) σ).2 := by
  obtain ⟨h1, h2⟩ := exec_gather (h := H) (I := Still pk d σ) (g := fun j => (fun a : Option _ => a.getD default) <$>
    ask (.seed (onGame (.standing r j)))) (v := fun j => Session.Real.reply ((expand d).1.2.to (fr d)) (ss pk d σ.1)
      seeds (ss pk d σ.1) (.standing r j)) (fun j s i => by
    rw [exec_map]
    refine ⟨?_, i.trans ⟨if_neg id, rfl, rfl, List.suffix_cons _ _⟩⟩
    rw [← i.1]
    exact congrArg (fun a : Option _ => a.getD default) (if_neg id)) (parties r) default (.refl σ)
  refine ⟨fun j hj => ?_, h2⟩
  rw [standing, h1]
  dsimp only
  rw [if_pos hj]
  exact ⟨@decide_eq_true_iff _ (_), @decide_eq_true_iff _ (_), @decide_eq_true_iff _ (_)⟩
theorem exec_listed (r : w.Run) (σ : w.State) : (exec H (listed r) σ).1 = (fun j =>
    if j ∈ parties r then (r.2 j).map (·.2.elim pk Prod.snd) else none) ∧ Still pk d σ (exec H (listed r) σ).2 := by
  refine exec_gather (I := Still pk d σ) (fun j s i => ?_) _ _ (.refl σ)
  rcases r.2 j with _ | ⟨a, π | v⟩
  · exact ⟨rfl, i⟩
  · exact ⟨rfl, i.trans ⟨rfl, rfl, rfl, List.suffix_cons _ _⟩⟩
  · exact ⟨rfl, i⟩
theorem exec_acts {σ : w.State} {n} (hn : σ.2.named = some n) (l : List (Phase.Act Zp w.τ))
    (hl : ∀ a ∈ l, (∃ j, a = .corrupt j) ∨ ∃ j, a = .erase j) :
    (exec H (l.forM fun x => (fun _ => ()) <$> ask (.keys (.act x))) σ).2 =
      (σ.1, { σ.2 with keys := l.foldl (KeysOpen.hostAt w.kem e.1 n.1).step σ.2.keys }) := by
  rw [exec_forM]
  induction l generalizing σ with
  | nil => rfl
  | cons a l ih =>
    have : (exec H ((fun _ => ()) <$> ask (.keys (.act a))) σ).2 =
        (σ.1, { σ.2 with keys := (KeysOpen.hostAt w.kem e.1 n.1).step σ.2.keys a }) := by
      rw [exec_map]
      change (host seeds pk ψ d e (.keys (.act a)) σ).2 = _
      rcases hl a List.mem_cons_self with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp only [host, hn] <;> rfl
    rw [List.foldl_cons, this, ih (by exact hn) fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    rfl

variable (pk d) in
/-- The phase follows the session's book. -/
structure Synced (xs : List w.SeedCall) (r : w.Run) (τ : Phase.Scene Zp w.τ) : Prop where
  exposed : τ.exposed = bared pk d xs r
  wiped : ∀ j ∈ τ.wiped, Erased pk d xs r j
  corrupt : ∀ j ∈ parties r, w.p.party r.1 j ∈ (bk pk d xs).corrupt → j ∈ τ.corrupt
  taken : τ.exposed ⊆ τ.corrupt
  erased : ∀ j ∈ parties r, Erased pk d xs r j → j ∈ τ.wiped
variable (pk d) in
structure Named (σ : w.State) (r : w.Run) (n : Left w.R × w.R) : Prop where
  named : σ.2.named = some n
  first : n.1.1 = parties r \ Session.dom (p := w.p) r.1 r.2
  same : parties r = w.keys.keys.base.committee
  size : w.p.f r.1 = w.f ∧ w.mine r.1
  test : (r, w.row n.2) ∈ (bk pk d σ.1).tailTests
theorem follow_spec (hl : w.keys.keys.limit = w.f) {σ : w.State} {r n} (hn : Named pk d σ r n)
    (h1 : σ.2.keys.exposed ⊆ bared pk d σ.1 r) (h2 : ∀ j ∈ σ.2.keys.wiped, Erased pk d σ.1 r j)
    (h3 : ∀ j ∈ bared pk d σ.1 r, j ∈ σ.2.keys.exposed ∨ j ∉ σ.2.keys.wiped) :
    let σ' := (exec H (follow r) σ).2
    Still pk d σ (σ'.1, σ.2) ∧ σ'.2.named = σ.2.named ∧ Synced pk d σ'.1 r σ'.2.keys ∧
      Phase.Host.Unmoved σ.2.keys σ'.2.keys := by
  obtain ⟨a1, a2⟩ := exec_standing (seeds := seeds) (pk := pk) (ψ := ψ) (d := d) (e := e) r σ
  intro σ'
  have sub : bared pk d σ.1 r ⊆ parties r := fun j h => (Session.Frame.mem_bared.1 h).1
  have e1 : {j ∈ parties r | ((exec H (standing r) σ).1 j).1} = bared pk d σ.1 r := by
    ext j
    rw [mem_filter]
    exact ⟨fun h => (a1 j h.1).1.1 h.2, fun h => ⟨sub h, (a1 j (sub h)).1.2 h⟩⟩
  have e2 : {j ∈ parties r | ((exec H (standing r) σ).1 j).2.1} = {j ∈ parties r | Erased pk d σ.1 r j} :=
    filter_congr fun j h => (a1 j h).2.1
  have e3 : {j ∈ parties r | ((exec H (standing r) σ).1 j).2.2.1} =
      {j ∈ parties r | w.p.party r.1 j ∈ (bk pk d σ.1).corrupt} := filter_congr fun j h => (a1 j h).2.2
  have e0 : σ' = _ := (congrArg Prod.snd (exec_bind (standing r) _ σ)).trans
    (exec_acts (n := n) (a2.2.2.1 ▸ hn.named) _ fun a ha => by
      simp only [List.mem_append, List.mem_map] at ha
      rcases ha with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
      exacts [.inl ⟨j, rfl⟩, .inr ⟨j, rfl⟩, .inl ⟨j, rfl⟩])
  rw [e1, e2, e3, a2.2.2.1] at e0
  have sd := bk_sound (pk := pk) (d := d) σ.1
  obtain ⟨b1, b2, b3, b4⟩ := Phase.Host.follow_all (KeysOpen.hostAt w.kem e.1 n.1) (bared pk d σ.1 r)
    {j ∈ parties r | Erased pk d σ.1 r j} {j ∈ parties r | w.p.party r.1 j ∈ (bk pk d σ.1).corrupt}
    (sub.trans hn.same.le) ((sd.1.2 _ hn.test).1.trans (hn.size.1.trans hl.symm).le) (fun j hj => by
      obtain ⟨j1, j2⟩ := mem_filter.1 hj
      rcases hx : r.2 j with _ | x
      · refine .inr (.inr ?_)
        change j ∈ n.1.1
        rw [hn.first]
        exact mem_sdiff.2 ⟨j1, fun c => by simpa [hx] using (Session.Frame.mem_listed.1 c).2⟩
      · refine or_assoc.1 (.inl (or_iff_not_imp_right.2 fun c => mem_filter.2 ⟨j1, ?_⟩))
        obtain ⟨π, p1, p2, p3, p4⟩ := not_not.1 fun g => c (Session.Frame.mem_bared.2 ⟨j1, x, hx, g⟩)
        exact ⟨π, (sd.2 π (by rw [p2, p3]; exact j2)).resolve_left p1, p2, p3, hx.trans (congrArg some p4)⟩)
    σ.2.keys h1 fun j hj => (h3 j hj).imp_right fun g => ⟨g, fun c => by
      change j ∈ n.1.1 at c
      rw [hn.first] at c
      obtain ⟨j1, x, hx, -⟩ := Session.Frame.mem_bared.1 hj
      exact (mem_sdiff.1 c).2 (Session.Frame.mem_listed.2 ⟨j1, by rw [Option.mem_def.1 hx]; rfl⟩)⟩
  have eb : bk pk d (exec H (standing r) σ).2.1 = bk pk d σ.1 := congrArg (·.book) a2.1
  rw [e0]
  refine ⟨⟨a2.1, a2.2.1, rfl, a2.2.2.2⟩, rfl, ⟨?_, fun j hj => ?_, fun j j1 j2 => ?_, b1.le.trans b3.2,
    fun j j1 j2 => (b2 j).2 (.inr (mem_filter.2 ⟨j1, by unfold Erased at j2 ⊢; rwa [eb] at j2⟩))⟩, b4⟩
  · exact b1.trans (by unfold bared; rw [eb])
  · unfold Erased
    rw [eb]
    exact ((b2 j).1 hj).elim (h2 j) fun g => (mem_filter.1 g).2
  · exact b3.1 (mem_filter.2 ⟨j1, eb ▸ j2⟩)

/-- The calls that the outer layer makes. -/
theorem only_follow {P : w.Inner → Prop} (h1 : ∀ y, P (.seed (onGame y)))
    (h3 : ∀ j, P (.keys (.act (.corrupt j))) ∧ P (.keys (.act (.erase j)))) (r : w.Run) : Only P (follow r) :=
  (only_gather (fun _ => (only_call (h1 _)).map _) _ _).bind fun _ => only_forM _ fun a ha => .map _ (only_call (by
    simp only [List.mem_append, List.mem_map] at ha
    rcases ha with (⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩
    exacts [(h3 j).1, (h3 j).2, (h3 j).1]))
theorem only_listed {P : w.Inner → Prop} (h1 : ∀ a, P (.seed (.signed (.verifyKey a)))) (r : w.Run) :
    Only P (listed r) := only_gather (fun j => by
  rcases r.2 j with _ | ⟨a, π | v⟩
  exacts [trivial, (only_call (h1 _)).map _, trivial]) _ _
theorem only_signPost {P : w.Inner → Prop} (r : w.Run) (j y c)
    (h1 : ∀ t, y.2.1 = .show t → P (.seed (.signed (.sign (w.p.party r.1 j) (.inl (r.1, j, t)) c))))
    (h2 : ∀ π, P (.sign π (j, y.1, y.2.1) c)) : Only P (signPost r j y c) := by
  unfold signPost
  split
  · exact only_call (h1 _ ‹_›)
  · exact (only_call (h2 _)).map _
  · trivial
theorem only_front' {P : w.Inner → Prop} (x : w.Call) (h0 : ∀ y, x = .seed y → P (.seed y))
    (h1 : ∀ y, P (.seed (.signed y))) (h2 : ∀ r u a, P (.begin r u a))
    (h3 : ∀ j, P (.keys (.act (.corrupt j))) ∧ P (.keys (.act (.erase j))))
    (h4 : ∀ t sg, x = .fix t sg → P (.keys (.act (.fix t)))) (h5 : ∀ y, ¬ (y matches .act _) → P (.keys y))
    (h6 : ∀ y, P (.seal y)) (h7 : ∀ j y sg c, x = .round j y sg c →
      (∀ z, P (.keys (.act (.round j z)))) ∧ ∀ π m, P (.sign π m c))
    (h8 : ∀ π, x = .phaseSeed π → P (.secret π)) (s) : Only P (front x s) := by
  have fo := only_follow (fun y => h1 _) h3
  have st : ∀ r, Only P (standing r) := fun r => only_gather (fun _ => (only_call (h1 _)).map _) _ _
  obtain ⟨o, n⟩ := s
  cases x with
  | seed y =>
    refine only_ite _ trivial ((only_call (h0 _ rfl)).bind fun _ => .bind ?_ fun _ => trivial)
    cases o
    exacts [trivial, fo _]
  | start r u =>
    exact only_ite _ trivial ((st r).bind fun _ => only_ite _ trivial ((only_call (h1 _)).bind fun _ =>
      only_ite _ trivial ((only_forM _ fun _ _ => (only_call (h1 _)).map _).bind fun _ => (only_call (h2 ..)).bind fun _ =>
        (fo r).bind fun _ => trivial)))
  | round j y sg c =>
    cases o with
    | none => trivial
    | some r =>
      refine (only_listed (fun _ => h1 _) r).bind fun _ => (only_call ((h7 _ _ _ _ rfl).1 _)).bind fun a =>
        .bind ?_ fun _ => trivial
      cases a.join.join
      exacts [trivial, only_signPost _ _ _ _ (fun _ _ => h1 _) fun _ => (h7 _ _ _ _ rfl).2 _ _]
  | fix t sg =>
    cases o with
    | none => trivial
    | some r =>
      simp only [front]
      refine Only.bind (only_gather (fun j => ?_) _ _) fun _ => Only.bind (only_gather (fun j => ?_) _ _) fun _ => ?_
      · exact only_call (h1 _)
      · exact only_call (h1 _)
      exact only_ite _ (((only_call (h4 _ _ rfl)).map _).bind fun _ => trivial) trivial
  | look y =>
    show Only P (ite _ _ _)
    split_ifs with c
    exacts [trivial, (only_call (h5 y c)).map _]
  | phaseSeed π => exact (only_call (h1 _)).bind fun _ => only_ite _ ((only_call (h8 _ rfl)).map _) trivial
  | «seal» y => exact (only_call (h6 y)).map _
theorem only_front {P : w.Inner → Prop} (x : w.Call) (h1 : ∀ y, P (.seed y)) (h2 : ∀ r u a, P (.begin r u a))
    (h3 : ∀ j, P (.keys (.act (.corrupt j))) ∧ P (.keys (.act (.erase j))))
    (h4 : ∀ t sg, x = .fix t sg → P (.keys (.act (.fix t)))) (h5 : ∀ y, ¬ (y matches .act _) → P (.keys y))
    (h6 : ∀ y, P (.seal y)) (h7 : ∀ j y sg c, x = .round j y sg c →
      (∀ z, P (.keys (.act (.round j z)))) ∧ ∀ π m, P (.sign π m c))
    (h8 : ∀ π, x = .phaseSeed π → P (.secret π)) (s) : Only P (front x s) :=
  only_front' x (fun _ _ => h1 _) (fun _ => h1 _) h2 h3 h4 h5 h6 h7 h8 s
theorem only_all (x : w.Call) (s) : Only (fun _ => True) (front x s) :=
  only_front x (fun _ => trivial) (fun _ _ _ => trivial) (fun _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ => trivial) (fun _ _ _ _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩)
    (fun _ _ => trivial) s
end Seed.EpochReal.World
