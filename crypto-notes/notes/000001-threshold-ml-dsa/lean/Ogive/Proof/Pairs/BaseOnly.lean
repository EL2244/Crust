import Ogive.Proof.Pairs.BaseMap
import Ogive.Proof.Shared.MarksSteps
/-! # The points that real code calls -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Pairs.Front (InB Hid)
section
variable {Z α β σ ι : Type} {V : Z → Type}
/-- Each call of the code meets W. -/
def Only (W : Z → Prop) : Prog Z V α → Prop | .ret _ => True | .draw _ k => ∀ b, Only W (k b) | .ask z k => W z ∧ ∀ r, Only W (k r)
namespace Only
variable {W W' : Z → Prop} {p q : Prog Z V α}
theorem mono (h : Only W p) (i : ∀ z, W z → W' z) : Only W' p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨i z h.1, fun r => ih r (h.2 r)⟩
theorem asked (h : Only W p) (G : (z : Z) → V z) : ∀ z ∈ asked G p, W z := by
  induction p with
  | ret a => exact fun _ m => nomatch m
  | draw l k ih => exact ih _ (h _)
  | ask z k ih => exact fun y m => (List.mem_append.1 m).elim (ih _ (h.2 _) y) fun e => List.mem_singleton.1 e ▸ h.1
/-- Two oracles that agree on W give one value and one list of points. -/
theorem congr (h : Only W p) {G G' : (z : Z) → V z} (e : ∀ z, W z → G z = G' z) : eval G p = eval G' p ∧ Hop.asked G p = Hop.asked G' p := by
  induction p with
  | ret a => exact ⟨rfl, rfl⟩
  | draw l k ih => exact ih _ (h _)
  | ask z k ih => simp only [eval_ask, Hop.asked, e z h.1, ih _ (h.2 _), and_self]
theorem pure (a : α) : Only W (Pure.pure a : Prog Z V α) := trivial
theorem call {z : Z} (h : W z) : Only W (Common.call z : Prog Z V _) := ⟨h, fun _ => trivial⟩
theorem bind {f : α → Prog Z V β} (h : Only W p) (h' : ∀ a, Only W (f a)) : Only W (p >>= f) := by
  show Only W (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map (j : α → β) (h : Only W p) : Only W (j <$> p) := h.bind fun _ => trivial
theorem ite {c : Prop} [Decidable c] (h : c → Only W p) (h' : ¬ c → Only W q) : Only W (if c then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem elim {o : Option β} {f : β → Prog Z V α} (h : Only W p) (h' : ∀ b, o = some b → Only W (f b)) : Only W (o.elim p f) := by
  cases o; exacts [h, h' _ rfl]
theorem each {n : ℕ} {f : Fin n → Prog Z V α} (h : ∀ i, Only W (f i)) : Only W (Common.each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i, Only W (f i)) : Only W (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => trivial
theorem step {x : OptionT (Prog Z V) α} {f : α → OptionT (Prog Z V) β} (h : Only W x.run) (h' : ∀ a, Only W (f a).run) : Only W (x >>= f).run :=
  bind (p := x.run) h fun | some a => h' a | none => trivial
theorem need {o : Option α} {f : α → OptionT (Prog Z V) β} (h : ∀ a, o = some a → Only W (f a).run) : Only W (Ogive.need o >>= f).run := by
  cases o; exacts [trivial, h _ rfl]
theorem lift (h : Only W p) : Only W (OptionT.lift p).run := h.bind fun _ => trivial
theorem stepEach {n : ℕ} {f : Fin n → OptionT (Prog Z V) α} (h : ∀ i, Only W (f i).run) : Only W (Common.each n f).run := by
  induction n with
  | zero => trivial
  | succ n ih => exact step (h 0) fun _ => step (ih fun i => h i.succ) fun _ => trivial
theorem orElse {s : σ} {x : OptionT (Prog Z V) (α × σ)} (h : Only W x.run) : Only W (Ogive.orElse s x) := h.map _
variable {hash : Bytes → Prog Z V Out} (h : ∀ y, Only W (hash y))
include h
theorem digest (pk : PK) (msg : Bytes) : Only W (digest hash pk msg) := (h _).bind fun _ => (h _).bind fun _ => trivial
theorem accepts (ω : ℕ) (pk : PK) (msg : Bytes) (s : Sig) : Only W (accepts hash ω pk msg s) :=
  bind (bind (bind (digest h _ _) fun _ => (h _).bind fun _ => trivial) fun _ => (h _).bind fun _ => trivial) fun _ => trivial
theorem steer (ρ : Row) (f : Form) (A t mu w y) : Only W (ρ.steer f hash A t mu w y) :=
  (each fun _ => h _).bind fun _ => (each fun _ => (h _).map _).bind fun _ => trivial
end Only
theorem only_bind_leaves {W : Z → Prop} {p : Prog Z V α} {f : α → Prog Z V β} {Q : α → Prop} (h : Only W p) (q : Leaves Q p)
    (h' : ∀ a, Q a → Only W (f a)) : Only W (p >>= f) := by
  show Only W (p.bind f)
  induction p with
  | ret a => exact h' a q
  | draw l k ih => exact fun b => ih b (h b) (q b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r) (q r)⟩
end

variable {slots : Bool} {Γ : Setting}
/-- Neither a commitment nor a shift. -/
def Mild : Point slots Γ → Prop | .commit .. | .shift .. => False | _ => True
/-- W holds at the hash of FIPS 204 and at all named points but commitments and shifts. -/
structure Wide (W : Ora slots Γ → Prop) : Prop where (fips : ∀ y, W (.inl y)) (mild : ∀ x, Mild x → W (onH x))
/-- No commitment, and neither a commitment nor a shift. -/
def NoCommit : Ora slots Γ → Prop | .inr (.inl (.commit ..)) => False | _ => True
def Unwritten : Ora slots Γ → Prop | .inr (.inl x) => Mild x | _ => True
theorem wide_askable : Wide (slots := slots) (Γ := Γ) Askable := ⟨fun _ => trivial, fun _ _ => trivial⟩
theorem wide_noCommit : Wide (slots := slots) (Γ := Γ) NoCommit := ⟨fun _ => trivial, fun x h => by cases x <;> trivial⟩
theorem wide_unwritten : Wide (slots := slots) (Γ := Γ) Unwritten := ⟨fun _ => trivial, fun _ h => h⟩
namespace Wide
variable {W : Ora slots Γ → Prop} (w : Wide W) {pid : Hash} {S : Seats slots Γ} {c : Fin 2}
include w
theorem fips' (y : Bytes) : Only W (Ogive.fips y : Pairs.Code slots Γ _) := .call (w.fips y)
theorem H {x : Point slots Γ} (m : Mild x) : Only W (Ogive.H x) := .call (w.mild x m)
theorem read (u : Under) (lk : Key) : Only W (u.read lk : Pairs.Code slots Γ _) := by cases u <;> exact w.H trivial
theorem digest (pk msg) : Only W (digest Ogive.fips pk msg : Pairs.Code slots Γ _) := .digest w.fips' _ _
theorem steer (A t mu y z) : Only W (Γ.ρ.steer (.pairs slots) Ogive.fips A t mu y z : Pairs.Code slots Γ _) := .steer w.fips' ..
theorem wins (new pk log o) : Only W (wins new pk log o : Pairs.Code slots Γ _) := .map _ (.accepts w.fips' ..)
theorem list {X Y : Type} (pk) (k : Ogive.Keeper (.pairs slots) Γ X Y) (r ready start) : Only W (Ogive.list pk k r ready start).run :=
  .step trivial fun _ => .step trivial fun _ => .step trivial fun _ => .step trivial fun _ => .step (.lift (w.digest _ _)) fun _ =>
    .step (.lift (w.H trivial)) fun _ => .step trivial fun _ => trivial
theorem picks {Y : Type} (sh : ∀ coin d k, W (onH (.shift coin d k))) (A t d₁) (l : Listed Y) (coin : Fin 2 → Key) (start n) :
    Only W (picks (f := .pairs slots) (Γ := Γ) A t d₁ l coin start n) :=
  .map _ (.mapM fun _ => .map _ (.step trivial fun _ => .step (.call (sh _ _ _)) fun _ => .step (w.steer ..) fun _ => trivial))
omit w in
theorem _root_.Ogive.Pairs.Sym.only_taken {p x} (h : W (onF (.link (S (mateOf p)) (S p) pid))) : Only W (taken pid S p x) := .map _ (.call h)
section
variable (h : W (onF (.pool (S.group c) pid)))
include h
theorem stream (x : Use Γ) : Only W (stream pid S c x) := .bind (.call h) fun _ => w.H trivial
theorem link {j : Fin 4} (e : groupOf j + 1 = c) : Only W (link pid S j) := by subst e; exact w.stream h _
theorem both {α : Type} {x : Fin 4 → Key → Pairs.Code slots Γ α} (m : ∀ j k, Only W (x j k)) :
    Only W (both (c + 1) fun j => do x j (← Pairs.link pid S j)) :=
  .bind ((w.link h (by rw [group_seat, two_succ])).bind fun _ => m _ _) fun _ =>
    .bind ((w.link h (by rw [group_seat, two_succ])).bind fun _ => m _ _) fun _ => trivial
theorem halfOf (d l) : Only W (halfOf pid S d c l) := w.stream h _
theorem coinOf (d) : Only W (coinOf pid S d c) :=
  .bind (w.both (x := fun _ k => Ogive.H (.across k d)) h fun _ _ => w.H trivial) fun _ =>
    .bind (.map _ (.each fun _ => .ite (fun _ => w.halfOf h _ _) fun _ => .pure _)) fun _ => .pure _
theorem keys (d n b) : Only W (keys pid S c d n b) := w.both (x := fun _ k => Ogive.H (.key k d n b)) h fun _ _ => w.H trivial
theorem begin (d) : Only W (Pairs.begin pid S c d) :=
  .bind (.bind (w.stream h _) fun _ => .bind (w.stream h _) fun _ => .pure _) fun _ =>
    .bind (w.both (x := fun _ k => Ogive.H (.start k d)) h fun _ _ => w.H trivial) fun _ => w.H trivial
theorem drawn (A toss j) : Only W (drawn A pid S toss j c).run :=
  .step (.map _ (w.stream h _)) fun _ => by dsimp only; rw [if_neg nofun]; trivial
end
theorem tested {x : Attempt} (h : W (onF (.pool (S.group c) x.pid))) (A s e) : Only W (tested S A s c x e) :=
  .bind (.map _ (w.stream h _)) fun _ => (w.stream h _).bind fun _ => trivial
theorem filled {p} (h : W (onF (.pool (S.group (groupOf p)) pid))) (x d n m) : Only W (filled pid S p x d n m) :=
  .ite (fun _ => trivial) fun _ => .map _ (w.stream h _)
theorem sdOf {i} (h : ∀ label, W (onF (.tag i label))) (a K) : Only W (sdOf i pid a K : Pairs.Code slots Γ _) :=
  .bind (w.H trivial) fun _ => .call (h _)
end Wide

/-! ## What may be asked -/
section
variable {S : Seats slots Γ} {pid : Hash} {i : Γ.Party} {k : Keeper slots Γ}
theorem askable_pool (h : Seated (.pairs slots) S) {c : Fin 2} (e : c ≠ hidden Γ) : Askable (onF (slots := slots) (.pool (S.group c) pid)) := group_other h e
theorem askable_other (h : Seated (.pairs slots) S) : Askable (onF (slots := slots) (.pool (S.group (hidden Γ + 1)) pid)) := askable_pool h (succ_ne _)
theorem askable_taken (h : Seated (.pairs slots) S) {p : Fin 4} (e : groupOf p = hidden Γ) :
    Askable (onF (slots := slots) (.link (S (mateOf p)) (S p) pid)) := .inl fun m => succ_ne _ ((e ▸ group_mate p).symm.trans ((seated_inB h).1 m))
theorem askable_answer (z : Ora slots Γ) : Only Askable z.answer := by
  rcases z with y | x | x
  · exact .call trivial
  · exact .call trivial
  refine .ite (fun m => .map _ (.call ?_)) fun _ => trivial
  cases x with
  | tag i _ => exact fun b => InB.ne_u b m
  | pool G _ => exact ⟨_, m, not_inB_u⟩
  | gate l j _ => exact fun b => m.elim (InB.ne_u b.1) (InB.ne_u b.2)
  | link l j _ => exact m.imp_left fun e b => InB.ne_u b e
  | _ => trivial
theorem askable_take (a K sd) : Only Askable (takeBlock k pid a K sd) := by
  refine .orElse (.step trivial fun _ => ?_)
  split
  · exact .step trivial fun _ => .step (.stepEach fun _ => .step (.lift (.call trivial)) fun _ => .step trivial fun _ => trivial) fun _ => trivial
  · trivial
theorem askable_open (n : ¬ InB i) (a K cm sum) : Only Askable (Ogive.open i k pid a K cm sum) :=
  .orElse <| .step trivial fun _ => .step (.lift (wide_askable.sdOf (fun _ => n) _ _)) fun _ => .step (.lift (.call trivial)) fun _ =>
    .step trivial fun _ => .step (.lift (.call trivial)) fun _ => .step (.lift (.each fun _ => .ite (fun _ => .call fun b => n b.2) fun _ => trivial)) fun _ =>
    .step (.lift (.each fun _ => .ite (fun _ => .call fun b => n b.1) fun _ => trivial)) fun _ => trivial
variable (n : ¬ InB i) (h : ∀ pid P, k.pools pid = some P → Seated (.pairs slots) P.S ∧ P.S P.p = i)
include n h
theorem group_of_pool {P} (e : k.pools pid = some P) : groupOf P.p ≠ hidden Γ := fun m => n ((h _ P e).2 ▸ (seated_inB (h _ P e).1).2 m)
theorem askable_commitA (A a K) : Only Askable (commitA A i pid k a K) := by
  refine only_bind_leaves (Q := fun r => ∀ P', r.2.pools pid = some P' → Seated (.pairs slots) P'.S ∧ P'.S P'.p = i) ?_ ?_ fun ⟨r, k'⟩ q => ?_
  · refine .elim trivial fun P e => .bind (wide_askable.sdOf (fun _ => n) _ _) fun _ => .bind (.call trivial) fun _ => .elim trivial fun _ _ =>
      .bind (.stepEach fun _ => .stepEach fun c => ?_) fun _ => trivial
    have e := (Option.filter_eq_some_iff.1 e).1
    split_ifs with m
    · exact wide_askable.drawn (askable_pool (h _ P e).1 (holds_iff.1 m.2 ▸ group_of_pool n h e)) ..
    · trivial
  · refine Post.leaves_imp (commit_commits A i k pid a K) fun r m P' e => ?_
    rcases m with ⟨-, m⟩ | ⟨P, o, -, m⟩
    · exact h _ _ (m ▸ e)
    have p := h _ P o.1
    rcases m with ⟨-, m⟩ | ⟨-, m | m⟩ <;> rw [m] at e <;>
      simp only [Keeper.act, Keeper.setPool, Keeper.setBlock, Keeper.drop, update_self, Option.some.injEq, reduceCtorEq] at e
    all_goals subst e; exact p
  · dsimp only; split
    · rename_i P e
      have p := q P e
      have b : groupOf P.p ≠ hidden Γ := fun m => n (p.2 ▸ (seated_inB p.1).2 m)
      exact .bind (wide_askable.link (askable_pool p.1 b) (by rw [group_mate, two_succ])) fun _ =>
        .bind (.call (.inl n)) fun _ => trivial
    · trivial
theorem askable_callA (A rest d₁ m value) : Only Askable (callA A rest k d₁ m value) :=
  .orElse <| .need fun _ _ => .need fun P e => .step trivial fun _ => .step trivial fun _ =>
    .step (.lift (wide_askable.tested (askable_pool (h _ P e).1 (group_of_pool n h e)) ..)) fun _ => trivial
end
end Ogive.Pairs.Sym
