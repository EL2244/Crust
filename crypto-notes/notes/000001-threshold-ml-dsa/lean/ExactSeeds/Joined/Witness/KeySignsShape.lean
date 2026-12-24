import ExactSeeds.Joined.Proof.BesideShape
import ExactSeeds.Joined.Statement.Keys
import ExactSeeds.Joined.Statement.Turns
/-! # The shape of the session beside corrupt parties -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Signing
open Classical Finset Function Common
open Shares (Engine)
open Proof
open Setup (Session toAll hashing)
open SeedEngine.Setting (Few)

section Tools
variable {Q α β γ : Type} {R : Q → Type} {ok : Q → Prop}
theorem via_only {p : Prog Q R α} (hp : Only ok p) {g : (c : Q) → Prog Q R (R c)} (h : ∀ c, ok c → g c = call c) : p.via g = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b))
  | ask c k ih =>
    show g c >>= _ = _
    rw [h c hp.1]
    exact congrArg (Prog.ask c) (funext fun r => ih r (hp.2 r))
variable {f : (c : Q) → R c → Option γ}
theorem few_after {p : Prog Q R α} (hp : Only ok p) (h : ∀ c r, ok c → f c r = none) {k : α → Prog Q R β} {m S}
    (hk : ∀ a, Few f m (k a) S) : Few f m (p >>= k) S := by
  induction p with
  | ret a => exact hk a
  | draw l k ih => exact fun b => ih b (hp b)
  | ask c k ih =>
    intro r
    rw [h c r hp.1, Option.toFinset_none, union_empty]
    exact ih r (hp.2 r)
theorem few_one {p : Prog Q R α} (hp : Only ok p) {v : γ} (h : ∀ c r, ok c → ∀ u ∈ f c r, u = v) {S} (hS : S ⊆ {v}) : Few f 1 p S := by
  induction p generalizing S with
  | ret a => exact card_le_card hS
  | draw l k ih => exact fun b => ih b (hp b) hS
  | ask c k ih => exact fun r => ih r (hp.2 r) (union_subset hS fun u hu => mem_singleton.2 (h c r hp.1 u (Option.mem_toFinset.1 hu)))
end Tools

variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session)
  (lead : G.H) (salt : J.E.H → J.E.Dg)
/-- The call is for an oracle or an honest party, it names no streams, and a start is on an input in `v`. -/
def Plain (v : J.E.Name → Prop) : J.Calls → Prop
  | .inl _ => True
  | .inr (.fix ..) => False
  | .inr (.start i z) => i ∉ C ∧ v z
  | .inr a => ∀ i ∈ a.party, i ∉ C
variable {v : J.E.Name → Prop}
theorem at_honest {j : G.H} (c : j ∉ C) : ∀ i ∈ some j, i ∉ C := fun _ e => Option.some.inj e ▸ c
theorem plain_all {P : Finset G.H} {f : G.H → J.Ask} (h : ∀ j, j ∉ C → Plain C v (.inr (f j))) : Only (Plain C v) (toAll (P \ C) f) :=
  Only.toAll fun j c => h j (mem_sdiff.1 c).2
theorem plain_hashing {α : Type} (p : Prog J.E.Hash _ α) : Only (Plain C v) (hashing p) :=
  (Only.all (ok := fun _ => True) (fun _ => trivial) p).via fun _ _ => .call trivial
theorem plain_send (z u) {f : G.H → J.Ask} (h : ∀ j, j ∉ C → Plain C v (.inr (f j))) : Only (Plain C v) (x.sendAll C z u f) :=
  Only.each _ fun j => .ite (by
    split_ifs with c
    exacts [(plain_hashing C _).map _, (Only.call (h j c)).map _]) (.pure _)
theorem plain_rounds (z) : ∀ n u o, Only (Plain C v) (x.roundsBeside C lead z n u o)
  | 0, _, _ => (plain_all C fun _ => at_honest C).map _
  | n + 1, _, _ => (plain_hashing C _).bind fun
    | some _ => (plain_send C x _ _ fun _ => at_honest C).bind fun _ => plain_rounds z n ..
    | none => trivial
theorem plain_steps (book) : ∀ (n : ℕ) (u : G.Sight) (m : G.Sent), Only (Plain C v) (x.stepsBeside H C pk book n u m)
  | 0, _, _ => trivial
  | n + 1, u, m => by
    have ch (r w) : Only (Plain C v) (Protocol.challenges Γ (fun z => (pure (H z) : J.Caller Out)) pk r w) := by
      unfold Protocol.challenges
      split
      · exact Only.bind trivial fun _ => .map _ (.each _ fun _ => trivial)
      · trivial
    unfold Session.stepsBeside
    split
    · trivial
    · trivial
    · exact (plain_all C fun _ => at_honest C).bind fun _ => (ch ..).bind fun _ => (Only.call trivial).bind fun _ =>
        plain_steps book n ..

/-- A program that follows the batch. It calls honest parties only, and reads known streams and points for corrupt parties only. -/
structure Follow where
  run : ∀ {J : Setup Γ G}, Online.Key → J.Session → (G.H → J.Book) → G.Dg → J.Caller (Option Sig)
  plain : ∀ {J : Setup Γ G} pk (x : J.Session) book d v, Only (Plain C v) (run pk x book d)
  same : ∀ {J : Setup Γ G} pk (x : J.Session) {t u k book book'} (d), (∀ j ∈ C, t = x.table ∧ u = x.streams ∧ k j = x.key j) →
    (∀ j ∈ C, book' j = book j) → run pk { x with table := t, streams := u, key := k } book' d = run pk x book d
variable (F : Follow C)
/-- The batch, and the program that follows it. -/
def signWith : J.Caller (Option Sig) := do
  match ← x.prepareBeside C lead salt with
  | some book => F.run pk x book ((book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest))
  | none => pure none
/-- The approvals, the salts and the name. -/
def opening : J.Caller (J.E.Name × J.E.Dg) := do
  let _ ← toAll (x.S \ C) (.approve · x.msg)
  let salts ← toAll (J.preparers x.y \ C) .draw
  let name := x.name fun j => match salts (J.holder.symm j) with | .salt g => g | _ => salt j
  (name, ·) <$> call (R := J.Answers) (.inl (.inl (.name name)))
/-- The batch on this name, and the program that follows it. -/
def closing (z : J.E.Name × J.E.Dg) : J.Caller (Option Sig) := do
  match ← toAll (J.preparers x.y \ C) (.start · z.1) >>= Aside.tail C x lead z.1 z.2 with
  | some book => F.run pk x book ((book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest))
  | none => pure none
/-- The chance that the session delivers a signature. -/
abbrev rated (a : Rho × Mat) (s : Pair) : ℝ := x.gets H C a s (signWith C (a, image a.2 s) x lead salt F)
theorem sign_eq : signWith C pk x lead salt F = .ask (.inr (.fix (fun _ => x.table) x.streams x.key)) fun _ =>
    opening C x salt >>= closing C pk x lead F := by
  have a : signWith C pk x lead salt F = call (R := J.Answers) (.inr (.fix (fun _ => x.table) x.streams x.key)) >>= fun _ =>
      opening C x salt >>= closing C pk x lead F := by
    rw [signWith, Aside.prepare_eq]
    simp only [opening, closing, LawfulMonad.bind_assoc, bind_map_left]
    rfl
  exact a
theorem plain_opening : Only (Plain C v) (opening C x salt) :=
  (plain_all C fun _ => at_honest C).bind fun _ => (plain_all C fun _ => at_honest C).bind fun _ => (Only.call trivial).map _
theorem plain_closing (z) (h : v z.1) : Only (Plain C v) (closing C pk x lead F z) := by
  refine Only.bind ((plain_all C (f := (.start · z.1)) fun _ c => And.intro c h).bind fun _ => ?_) fun
    | none => trivial
    | some _ => F.plain ..
  unfold Aside.tail
  generalize J.X.parse _ = o
  cases o
  exacts [trivial, (plain_send C x _ _ fun _ => at_honest C).bind fun _ => (plain_rounds ..).bind fun _ => trivial]

/-! ## Known streams and points are read for corrupt parties only -/

variable {t : J.E.Table} {u : G.Streams} {k : G.H → G.Wires} (same : ∀ j ∈ C, t = x.table ∧ u = x.streams ∧ k j = x.key j)
include same
theorem send_eq (z w f f') (e : ∀ j, f j = f' j) : Session.sendAll C { x with table := t, streams := u, key := k } z w f = x.sendAll C z w f' :=
  congrArg (each Γ.N) (funext fun j => by
    by_cases c : j ∈ C
    · rw [(same j c).1]; simp only [if_pos c]
    · rw [e j]; simp only [if_neg c])
theorem rounds_eq (z) : ∀ n w o, Session.roundsBeside C { x with table := t, streams := u, key := k } lead z n w o =
    x.roundsBeside C lead z n w o
  | 0, _, _ => rfl
  | n + 1, _, _ => bind_congr fun
    | some _ => congrArg₂ bind (send_eq C x same _ _ _ _ fun _ => rfl) (funext fun _ => rounds_eq z n ..)
    | none => rfl
variable {book book' : G.H → J.Book} (books : ∀ j ∈ C, book' j = book j)
include books
theorem gather_eq (w o) : Session.gatherBeside C pk { x with table := t, streams := u, key := k } book' w o = x.gatherBeside C pk book w o :=
  sum_congr rfl fun j _ => by
    by_cases c : j ∈ C
    · simp only [if_pos c, books j c, (same j c).2.1, (same j c).2.2]
    · simp only [if_neg c]
theorem steps_eq : ∀ n w m, Session.stepsBeside H C pk { x with table := t, streams := u, key := k } book' n w m =
    x.stepsBeside H C pk book n w m
  | 0, _, _ => rfl
  | n + 1, w, m => by
    unfold Session.stepsBeside
    split
    · rfl
    · rfl
    · refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only
      rw [gather_eq C pk x same books, steps_eq n]
theorem run_eq (na ng g) : Session.runPartBeside H C pk { x with table := t, streams := u, key := k } na ng book' g =
    x.runPartBeside H C pk na ng book g := by
  refine bind_congr fun o => if_congr .rfl rfl (bind_congr fun _ => ?_)
  have last (n w o) : Session.stepsBeside H C pk { x with table := t, streams := u, key := k } book' n w
      (Session.gatherBeside C pk { x with table := t, streams := u, key := k } book' w o) =
      x.stepsBeside H C pk book n w (x.gatherBeside C pk book w o) := by
    rw [gather_eq C pk x same books, steps_eq H C pk x same books]
  refine if_congr .rfl (congrArg₂ bind (congrArg _ (funext fun i => congrArg _ (sum_congr rfl fun j _ => ?_))) (funext fun _ => last ..))
    (bind_congr fun _ => last ..)
  by_cases c : j ∈ C
  · rw [(same j c).2.1]; rfl
  · simp only [if_neg c]
omit books
theorem closing_eq (z) : closing C pk { x with table := t, streams := u, key := k } lead F z = closing C pk x lead F z := by
  refine (LawfulMonad.bind_assoc ..).trans (Eq.trans (bind_congr fun b => ?_) (LawfulMonad.bind_assoc ..).symm)
  unfold Aside.tail
  generalize J.X.parse z.1 = o
  cases o with
  | none => exact (pure_bind ..).trans (pure_bind ..).symm
  | some y =>
    refine (LawfulMonad.bind_assoc ..).trans (Eq.trans ?_ (LawfulMonad.bind_assoc ..).symm)
    refine congrArg₂ bind (send_eq C x same _ _ _ _ fun i => congrArg _ (sum_congr rfl fun j _ => ?_)) (funext fun o => ?_)
    · by_cases c : j ∈ C
      · rw [(same j c).1]
      · simp only [if_neg c]
    refine (LawfulMonad.bind_assoc ..).trans (Eq.trans ?_ (LawfulMonad.bind_assoc ..).symm)
    refine congrArg₂ bind (rounds_eq C x lead same ..) (funext fun w => (pure_bind ..).trans (Eq.trans ?_ (pure_bind ..).symm))
    cases w with
    | none => rfl
    | some w => exact F.same pk x _ same fun j c => by rw [(same j c).1]
omit same
/-- One run on `na` attempts and `ng` gates follows the batch. -/
def partRun (na ng : ℕ) : Follow C where
  run pk x := x.runPartBeside H C pk na ng
  plain _ _ _ _ _ := (plain_all C fun _ => at_honest C).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
    ((plain_all C fun _ => at_honest C).bind fun _ => plain_steps ..) ((Only.pure _).bind fun _ => plain_steps ..))
  same pk x _ _ _ _ _ d a b := run_eq H C pk x a b na ng d
theorem signWith_part (na ng) : signWith C pk x lead salt (partRun H C na ng) = x.signPartBeside H C pk na ng lead salt := rfl
theorem rated_all {na ng} (e : x.y.r.attempts.length = na ∧ x.y.r.gates = ng) (a s) :
    rated H C x lead salt (partRun H C na ng) a s = x.deliversBeside H C a s lead salt := by
  obtain ⟨rfl, rfl⟩ := e; rfl
end ExactSeeds.Joined.Witness.Signing
