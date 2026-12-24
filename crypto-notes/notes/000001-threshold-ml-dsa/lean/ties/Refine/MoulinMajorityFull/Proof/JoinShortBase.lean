import Refine.MoulinMajorityFull.Proof.JoinUnspent
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : MoulinMajority.Setup} {α β γ D O E : Type} {X : Tables}

def ShortWord (m : Option Bytes) : Prop := ∀ y, m = some y → y.length < 2 ^ 32
def ShortQ : Query → Prop | .trade m | .leave m => ShortWord m | _ => True
def ShortWords (q : Prog Query Query.Ans α) : Prop := AllQ ShortQ q
def Line.Short (l : Line) : Prop := (∀ m, l.out = some m → ShortWord m) ∧ ∀ m, l.left = some m → ShortWord m

theorem Line.Short.onHost {l : Line} (h : l.Short) (is make) : (l.onHost is make).2.Short := by
  unfold Line.onHost; repeat' split
  all_goals exact h
theorem Line.Short.trade {l : Line} (h : l.Short) {m} (hm : ShortWord m) : (l.trade m).2.Short := by
  unfold Line.trade; repeat' split
  exacts [h, ⟨h.1, nofun⟩, ⟨fun _ e => Option.some.inj e ▸ hm, nofun⟩, h]
theorem Line.Short.leave {l : Line} (h : l.Short) {m} (hm : ShortWord m) : (l.leave m).Short := by
  unfold Line.leave; split
  exacts [h, ⟨h.1, fun _ e => Option.some.inj e ▸ hm⟩]
theorem ShortWords.exec {q : Prog Query Query.Ans α} (h : ShortWords q) {l : Line} (hl : l.Short) : (MoulinMajorityFull.exec X q l).2.Short := by
  have on {l : Line} (hl : l.Short) {is make a l'} (e : l.onHost is make = (a, l')) : l'.Short := by
    have := hl.onHost is make; rwa [e] at this
  induction h generalizing l with
  | ret a => exact hl
  | draw p k _ ih => exact ih _ hl
  | ask q k hq _ ih =>
    cases q with
    | spent => exact hl
    | fn _ | ora _ => exact ih _ hl
    | leave m => exact ih _ (hl.leave hq)
    | trade m =>
      have := hl.trade hq
      simp only [MoulinMajorityFull.exec]; split <;> rename_i e <;> rw [e] at this
      exacts [ih _ this, this]
    | _ => simp only [MoulinMajorityFull.exec]; split <;> rename_i e; exacts [ih _ (on hl e), on hl e]
theorem exec_goes {q : Prog Query Query.Ans α} (h : NoSpent q) (host : Host) (made : List Answer) (left) (l' : Line) :
    exec X q ⟨[], some host, made, none, left, false⟩ ≠ (.spent, l') ∧
      (exec X q ⟨[], some host, made, none, left, false⟩ = (.stop, l') → l'.out ≠ none) := by
  induction h generalizing host made left with
  | ret a => exact ⟨nofun, nofun⟩
  | draw p k _ ih => exact ih _ host made left
  | ask q k hq _ ih =>
    cases q with
    | spent => exact absurd rfl hq
    | trade m => exact ⟨nofun, fun e => by cases e; exact nofun⟩
    | _ => exact ih _ _ _ _
theorem ShortWord.fits {y : Bytes} (h : ShortWord (some y)) : y.length ≤ Aeneas.Std.Usize.max := by
  have := h y rfl
  have : 2 ^ 32 - 1 ≤ Aeneas.Std.Usize.max := by have := Aeneas.Std.Usize.bounds_eq; scalar_tac
  omega
theorem step_fits {run : D → Line → Aeneas.Std.Result (Aeneas.Std.core.result.Result O E × Line)} {kind} {P : Prg β} {R}
    (hs : ShortWords P.run) {c c' : Chain D} {h h' : Host} {stood : Stood O E} {got : Option Got}
    (hm : Meets X id kind (run c.duty (Line.start (c.tape ++ (got.map Answer.got).toList) (some h))) P
      (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) R)
    (hgood : ∀ z ∈ pointsAsked X P.run (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)), Risky z → ¬ Bad X z)
    (goes : ∀ l', exec X P.run (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) ≠ (.spent, l') ∧
      (exec X P.run (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) = (.stop, l') → l'.out ≠ none))
    (e : c.step run h got = .ok (stood, c', h')) :
    (∀ m, stood = .waiting (some m) → m.length ≤ Aeneas.Std.Usize.max) ∧
      ∀ w, c'.left = some (some w) → w.length ≤ Aeneas.Std.Usize.max := by
  have hl := hs.exec (X := X) (l := Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) ⟨nofun, nofun⟩
  obtain ⟨t, l, et, sl⟩ : ∃ t l, run c.duty (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) = .ok (t, l) ∧ l.Short := by
    have hm := hm hgood
    rcases ex : exec X P.run (Line.start (c.tape ++ (got.map Answer.got).toList) (some h)) with ⟨(y | b) | _ | _, l'⟩ <;>
      rw [ex] at hm hl
    · obtain ⟨t, L, a, rfl, -⟩ := hm; exact ⟨t, L, a, hl⟩
    · obtain ⟨t, L, a, rfl, -⟩ := hm; exact ⟨t, L, a, hl⟩
    · obtain ⟨t, L, a, rfl, -⟩ := hm ((goes l').2 ex); exact ⟨t, L, a, hl⟩
    · exact absurd ex (goes l').1
  unfold Line.start at et
  simp only [Chain.step, et, Aeneas.Std.bind_tc_ok] at e
  have e := Aeneas.Std.Result.ok.injEq .. ▸ e
  split at e <;> cases e
  · next m o => exact ⟨fun y u => by cases u; exact (sl.1 _ o).fits, fun w u => (sl.2 _ u).fits⟩
  all_goals exact ⟨nofun, fun w u => (sl.2 _ u).fits⟩

namespace Short
inductive All (Q : α → Prop) : Prog Query Query.Ans α → Prop
  | ret {a} : Q a → All Q (.ret a)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ x, All Q (k x)) → All Q (.draw p k)
  | ask {q : Query} {k} : ShortQ q → (∀ r, All Q (k r)) → All Q (.ask q k)
theorem All.words {Q : α → Prop} {q} (h : All Q q) : ShortWords q := by
  induction h with
  | ret => exact .ret _
  | draw _ ih => exact .draw _ _ ih
  | ask a _ ih => exact .ask _ _ a ih
theorem All.bind {Q : α → Prop} {Q' : β → Prop} {q} (h : All Q q) {f : α → Prog Query Query.Ans β}
    (hf : ∀ a, Q a → All Q' (f a)) : All Q' (q >>= f) := by
  induction h with
  | ret a => exact hf _ a
  | draw _ ih => exact .draw ih
  | ask a _ ih => exact .ask a ih
structure SP (Q : α → Prop) (p : Prg α) : Prop where out : All (fun r => ∀ a, r = .ok a → Q a) p.run
abbrev QP (p : Prg α) : Prop := SP (fun _ => True) p
variable {Q : α → Prop} {Q' : β → Prop}
theorem SP.pure {a : α} (h : Q a) : SP Q (Pure.pure a) := ⟨.ret fun _ e => by cases e; exact h⟩
theorem SP.halt (h : Halt) : SP Q (MoulinMajorityFull.halt h) := ⟨.ret nofun⟩
theorem SP.need (p : Prop) [Decidable p] (h : Halt) : QP (MoulinMajorityFull.need p h) := by
  unfold MoulinMajorityFull.need; split
  exacts [.pure trivial, .halt h]
theorem SP.query {q : Query} (h : ShortQ q) : QP (MoulinMajorityFull.query q) := ⟨.ask h fun _ => .ret fun _ _ => trivial⟩
theorem SP.bind {p : Prg α} {f : α → Prg β} (hp : SP Q p) (hf : ∀ a, Q a → SP Q' (f a)) : SP Q' (p >>= f) := ⟨by
  rw [ExceptT.run_bind]
  refine hp.1.bind fun r h => ?_
  rcases r with _ | a
  exacts [.ret nofun, (hf a (h a rfl)).1]⟩
theorem SP.then {p : Prg α} {f : α → Prg β} (hp : QP p) (hf : ∀ a, SP Q' (f a)) : SP Q' (p >>= f) := hp.bind fun a _ => hf a
theorem SP.map {p : Prg α} {f : α → β} (hp : SP Q p) (h : ∀ a, Q a → Q' (f a)) : SP Q' (f <$> p) := by
  rw [← bind_pure_comp]; exact hp.bind fun a u => .pure (h a u)
theorem SP.mono {Q₁ : α → Prop} {p : Prg α} (hp : SP Q p) (h : ∀ a, Q a → Q₁ a) : SP Q₁ p := by
  rw [← id_map p]; exact hp.map h
theorem QP.map {p : Prg α} {f : α → β} (hp : QP p) : QP (f <$> p) := SP.map hp fun _ _ => trivial
theorem QP.seq {p : Prg (α → β)} {q : Prg α} (hp : QP p) (hq : QP q) : QP (p <*> q) := by
  rw [seq_eq_bind_map]; exact hp.then fun _ => hq.map
theorem SP.mapM {f : α → Prg β} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, SP (P a) (f a)) → SP (List.Forall₂ P l) (l.mapM f)
  | [], _ => .pure .nil
  | a :: l, h => by
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun _ u => (SP.mapM fun a m => h a (by simp [m])).bind fun _ v => .pure (.cons u v)
theorem QP.mapM {f : α → Prg β} {l : List α} (h : ∀ a, QP (f a)) : QP (l.mapM f) :=
  (SP.mapM (P := fun _ _ => True) fun a _ => h a).mono fun _ _ => trivial
theorem SP.foldlM {I : γ → Prop} {f : γ → β → Prg γ} (h : ∀ c x, I c → SP I (f c x)) : ∀ {l : List β} {c}, I c → SP I (l.foldlM f c)
  | [], _, u => .pure u
  | x :: _, c, u => (h c x u).bind fun _ v => SP.foldlM h v
theorem QP.filterM {f : α → Prg Bool} {l : List α} (h : ∀ a, QP (f a)) : QP (l.filterM f) := by
  have aux (l acc : List α) : QP (List.filterAuxM f l acc) := by
    induction l generalizing acc with
    | nil => exact .pure trivial
    | cons y l ih => exact (h y).then fun _ => ih _
  exact (aux l []).then fun _ => .pure trivial
theorem QP.each : ∀ {n : ℕ} {f : Fin n → Prg β}, (∀ i, QP (f i)) → QP (Common.each n f)
  | 0, _, _ => .pure trivial
  | _ + 1, _, h => (h 0).then fun _ => (QP.each fun i => h i.succ).then fun _ => .pure trivial
structure SR (Q : α → Here G → Prop) (x : Run G α) (H : Here G) : Prop where out : SP (fun r => Q r.1 r.2) (x.run H)
variable {S : α → Here G → Prop} {S' : β → Here G → Prop} {H : Here G}
theorem SR.pure {a : α} (h : S a H) : SR S (Pure.pure a) H := ⟨.pure h⟩
theorem SR.bind {x : Run G α} {f : α → Run G β} (hx : SR S x H) (hf : ∀ a H', S a H' → SR S' (f a) H') : SR S' (x >>= f) H :=
  ⟨by rw [StateT.run_bind]; exact hx.1.bind fun r u => (hf r.1 r.2 u).1⟩
theorem SR.lift {p : Prg α} (hp : SP Q p) : SR (fun a H' => Q a ∧ H' = H) (MoulinMajorityFull.lift p) H := ⟨hp.bind fun _ u => .pure ⟨u, rfl⟩⟩
theorem SR.lift_bind {p : Prg α} {f : α → Run G β} (hp : SP Q p) (hf : ∀ a, Q a → SR S' (f a) H) : SR S' (MoulinMajorityFull.lift p >>= f) H :=
  (SR.lift hp).bind fun a _ u => u.2 ▸ hf a u.1
theorem SR.then {p : Prg α} {f : α → Run G β} (hp : QP p) (hf : ∀ a, SR S' (f a) H) : SR S' (MoulinMajorityFull.lift p >>= f) H :=
  .lift_bind hp fun a _ => hf a
theorem SR.halt (h : Halt) : SR S (MoulinMajorityFull.lift (MoulinMajorityFull.halt h)) H := ⟨⟨.ret nofun⟩⟩
theorem SR.get_bind {f : Here G → Run G β} (hf : SR S' (f H) H) : SR S' (get >>= f) H := ⟨hf.1⟩
theorem SR.set_bind {H' : Here G} {f : PUnit → Run G β} (hf : SR S' (f ⟨⟩) H') : SR S' (MonadStateOf.set H' >>= f) H := ⟨hf.1⟩
theorem SR.set {S : PUnit → Here G → Prop} {H' : Here G} (h : S ⟨⟩ H') : SR S (MonadStateOf.set H') H := ⟨.pure h⟩
theorem SR.map {x : Run G α} {f : α → β} (hx : SR S x H) (h : ∀ a H', S a H' → S' (f a) H') : SR S' (f <$> x) H := by
  rw [← bind_pure_comp]; exact hx.bind fun a H' u => .pure (h a H' u)
theorem SR.words {x : Run G α} (h : SR S x H) : ShortWords (Run.prog x H) := h.1.1.words
end Short
end Refine.MoulinMajorityFull
