import Refine.MoulinMajorityFull.Proof.CoordinatorClaim
import Refine.MoulinMajorityFull.Proof.LocalRulesReplay
/-! # Rules for programs that track one another

Along is Tracks with a relation that also reads the points asked so far, so that its proofs compose. Runs gives the
value of a program on the oracles with the points that it asks, and Evals the value of a part of the game's
coordinator that calls oracles alone. The claims read Point.at and Runs, and the rest serves the proofs. -/
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β γ δ : Type} {X : Tables}

inductive Along (X : Tables) (Halts : List Point → Prop) (F : α → Prop) (F' : β → Prop) (R : List Point → α → β → Prop) :
    List Point → Play G α → Play G β → Prop
  | halts {log p q} : Halts log → Along X Halts F F' R log p q
  | free {log a q} : F a → Along X Halts F F' R log (.ret a) q
  | free' {log p b} : F' b → Along X Halts F F' R log p (.ret b)
  | ret {log a b} : R log a b → Along X Halts F F' R log (.ret a) (.ret b)
  | ora {log z k q} : Along X Halts F F' R (.inl z :: log) (k (X.ora z)) q → Along X Halts F F' R log (.ask (.inl (.ora z)) k) q
  | fn {log f k q} : Along X Halts F F' R (.inr f :: log) (k (X.call f)) q → Along X Halts F F' R log (.ask (.inl (.fn f)) k) q
  | ora' {log p z k} : Along X Halts F F' R log p (k (X.ora z)) → Along X Halts F F' R log p (.ask (.inl (.ora z)) k)
  | fn' {log p f k} : Along X Halts F F' R log p (k (X.call f)) → Along X Halts F F' R log p (.ask (.inl (.fn f)) k)
  | ask {log x k k'} : (∀ y, x = .inl y → y.isOra = false) → (∀ r, Along X Halts F F' R log (k r) (k' r)) →
      Along X Halts F F' R log (.ask x k) (.ask x k')
  | draw {log} {γ : Type} {d : PMF γ} {k k'} : (∀ r, Along X Halts F F' R log (k r) (k' r)) →
      Along X Halts F F' R log (.draw d k) (.draw d k')
variable {Halts : List Point → Prop} {F : α → Prop} {F' : β → Prop} {log : List Point}
theorem Along.tracks {R : α → β → Prop} {p : Play G α} {q : Play G β} (h : Along X Halts F F' (fun _ => R) log p q) :
    Tracks X Halts F F' R log p q := by
  induction h with
  | halts h => exact .halts h
  | free h => exact .free h
  | free' h => exact .free' h
  | ret h => exact .ret h
  | ora _ ih => exact .ora ih
  | fn _ ih => exact .fn ih
  | ora' _ ih => exact .ora' ih
  | fn' _ ih => exact .fn' ih
  | ask h _ ih => exact .ask h ih
  | draw _ ih => exact .draw ih
theorem Along.bind {R : List Point → α → β → Prop} {E : γ → Prop} {E' : δ → Prop} {R' : List Point → γ → δ → Prop}
    {p : Play G α} {q : Play G β} {f : α → Play G γ} {g : β → Play G δ} (h : Along X Halts F F' R log p q)
    (u : ∀ log' a b, log <:+ log' → R log' a b → Along X Halts E E' R' log' (f a) (g b))
    (hF : ∀ a, F a → ∃ c, f a = .ret c ∧ E c) (hF' : ∀ b, F' b → ∃ c, g b = .ret c ∧ E' c) :
    Along X Halts E E' R' log (p.bind f) (q.bind g) := by
  induction h with
  | halts h => exact .halts h
  | free h => obtain ⟨c, e, hc⟩ := hF _ h; rw [Prog.bind, e]; exact .free hc
  | free' h => obtain ⟨c, e, hc⟩ := hF' _ h; rw [Prog.bind, e]; exact .free' hc
  | ret h => exact u _ _ _ List.suffix_rfl h
  | ora _ ih => exact .ora (ih fun l a b s => u l a b ((List.suffix_cons _ _).trans s))
  | fn _ ih => exact .fn (ih fun l a b s => u l a b ((List.suffix_cons _ _).trans s))
  | ora' _ ih => exact .ora' (ih u)
  | fn' _ ih => exact .fn' (ih u)
  | ask h _ ih => exact .ask h fun r => ih r u
  | draw _ ih => exact .draw fun r => ih r u

/-- The value of the tables X at an oracle point. -/
def Point.at (X : Tables) : (z : Point) → z.Ans | .inl z => X.ora z | .inr f => X.call f
/-- At the tables X the program asks the points l, newest first, and gives a. A draw is read as one fixed value of its
support. -/
inductive Runs (X : Tables) : Orc α → List Point → α → Prop
  | ret a : Runs X (.ret a) [] a
  | ask {z k l a} : Runs X (k (Point.at X z)) l a → Runs X (.ask z k) (l ++ [z]) a
  | draw {γ : Type} {d : PMF γ} {k l a} : Runs X (k d.support_nonempty.some) l a → Runs X (.draw d k) l a
theorem runs_total (p : Orc α) : ∃ l a, Runs X p l a := by
  induction p with
  | ret a => exact ⟨_, _, .ret a⟩
  | draw d k ih => obtain ⟨l, a, h⟩ := ih d.support_nonempty.some; exact ⟨l, a, .draw h⟩
  | ask z k ih => obtain ⟨l, a, h⟩ := ih (Point.at X z); exact ⟨_, a, .ask h⟩
theorem Runs.bind {p : Orc α} {f : α → Orc β} {l l' a b} (h : Runs X p l a) (u : Runs X (f a) l' b) : Runs X (p.bind f) (l' ++ l) b := by
  induction h with
  | ret a => rw [List.append_nil]; exact u
  | ask _ ih => rw [← List.append_assoc]; exact .ask (ih u)
  | draw _ ih => exact .draw (ih u)
theorem Runs.unique {p : Orc α} {l l' a a'} (h : Runs X p l a) (h' : Runs X p l' a') : l = l' ∧ a = a' := by
  induction h generalizing l' with
  | ret a => cases h'; exact ⟨rfl, rfl⟩
  | ask _ ih => cases h' with | ask h' => exact ⟨by rw [(ih h').1], (ih h').2⟩
  | draw _ ih => cases h' with | draw h' => exact ih h'
theorem Orc.play_bind (p : Orc α) (f : α → Orc β) : (Orc.play (p.bind f) : Play G β) = (Orc.play p).bind fun a => Orc.play (f a) := by
  induction p with
  | ret a => rfl
  | draw d k ih => exact ih _
  | ask z k ih => cases z <;> exact congrArg _ (funext ih)
theorem runs_pure (a : α) : Runs X (pure a : Mo α).run [] (some a) := .ret _
theorem runs_failure : Runs X (failure : Mo α).run [] none := .ret _
theorem runs_bind {p : Mo α} {f : α → Mo β} {l l' a b} (h : Runs X p.run l (some a)) (u : Runs X (f a).run l' b) :
    Runs X (p >>= f).run (l' ++ l) b := h.bind u
theorem runs_bind_none {p : Mo α} {f : α → Mo β} {l} (h : Runs X p.run l none) : Runs X (p >>= f).run l none := by
  rw [← List.nil_append l]; exact h.bind (.ret none)
theorem runs_map {p : Mo α} {f : α → β} {l a} (h : Runs X p.run l a) : Runs X (f <$> p).run l (a.map f) := by
  cases a with
  | none => exact runs_bind_none h
  | some a => simpa using runs_bind (f := fun a => pure (f a)) h (runs_pure _)
def asked (X : Tables) : Prog Query Query.Ans α → Line → List Point
  | .ret _, _ => []
  | .draw p k, l => asked X (k p.support_nonempty.some) l
  | .ask q k, l => match q, k with
    | .fn f, k => asked X (k (X.call f)) l ++ [.inr f]
    | .ora z, k => asked X (k (X.ora z)) l ++ [.inl z]
    | .trade m, k => match l.trade m with | (some r, l') => asked X (k r) l' | (none, _) => []
    | .leave m, k => asked X (k ()) (l.leave m)
    | _, _ => []
def Bare (l : Line) : Prop := l.host = none ∧ ∀ a ∈ l.past, ∃ r, a = .got r
theorem runs_onLine (p : Prog Query Query.Ans α) : ∀ l, Bare l → l.stopped = false → Runs X (onLine p l) (asked X p l) (exec X p l) := by
  induction p with
  | ret a => exact fun _ _ _ => .ret _
  | draw p k ih => exact fun l => ih _ l
  | ask q k ih =>
    rintro ⟨past, host, made, out, left, stopped⟩ ⟨rfl, hp⟩ rfl
    have host (is make) (hi : ∀ r, is (.got r) = false) : Line.onHost ⟨past, none, made, out, left, false⟩ is make =
        (none, ⟨past, none, made, out, left, true⟩) := by
      rcases past with _ | ⟨a, rest⟩
      · rfl
      · obtain ⟨r, rfl⟩ := hp a (by simp); simp [Line.onHost, hi]
    cases q with
    | fn f => exact .ask (z := .inr f) (ih _ _ ⟨rfl, hp⟩ rfl)
    | ora z => exact .ask (z := .inl z) (ih _ _ ⟨rfl, hp⟩ rfl)
    | leave m => exact ih _ _ ⟨rfl, hp⟩ rfl
    | spent => exact .ret _
    | trade m =>
      rcases past with _ | ⟨a, rest⟩
      · exact .ret _
      · obtain ⟨r, rfl⟩ := hp a (by simp)
        exact ih r ⟨rest, none, made, out, none, false⟩ ⟨rfl, fun a h => hp a (by simp [h])⟩ rfl
    | fresh pu => simp only [onLine, asked, exec, Line.fresh]; rw [host _ _ fun _ => rfl]; exact .ret _
    | lacks a => simp only [onLine, asked, exec, Line.lacks]; rw [host _ _ fun _ => rfl]; exact .ret _
    | create a x => simp only [onLine, asked, exec, Line.create]; rw [host _ _ fun _ => rfl]; exact .ret _
    | filled e => simp only [onLine, asked, exec, Line.filled]; rw [host _ _ fun _ => rfl]; exact .ret _
    | dec c => simp only [onLine, asked, exec, Line.dec]; rw [host _ _ fun _ => rfl]; exact .ret _
abbrev taped (tape : List Got) : Line := Line.start (tape.map .got) none
theorem runs_onTape (p : Prg α) (tape : List Got) :
    Runs X (onTape p tape).run (asked X p.run (taped tape)) (some (exec X p.run (taped tape))) := by
  rw [← List.nil_append (asked ..)]
  exact (runs_onLine (X := X) p.run (taped tape) ⟨rfl, by simp [Line.start]⟩ rfl).bind (.ret _)
def Computes (X : Tables) (p : Prg α) (a : α) : Prop := ∀ l, exec X p.run l = (.ok (.ok a), l)
theorem runs_compute {p : Prg α} {a} (h : Computes X p a) : Runs X (compute p).run (asked X p.run (taped [])) (some a) := by
  have := runs_onTape (X := X) p []
  rw [h] at this
  rw [← List.nil_append (asked ..)]; exact runs_bind this (runs_pure a)
theorem computes_pure (a : α) : Computes X (pure a) a := fun _ => rfl
theorem Computes.bind {p : Prg α} {f : α → Prg β} {a b} (h : Computes X p a) (u : Computes X (f a) b) : Computes X (p >>= f) b :=
  fun l => (exec_bind X p.run _ l).trans (by rw [h l]; exact u l)
theorem Computes.map {p : Prg α} {a} (f : α → β) (h : Computes X p a) : Computes X (f <$> p) (f a) :=
  fun l => (exec_bind X p.run _ l).trans (by rw [h l]; rfl)
theorem computes_fn (f : Fun) : Computes X (query (.fn f)) (X.call f) := fun _ => rfl
theorem computes_ora (z : Ora) : Computes X (query (.ora z)) (X.ora z) := fun _ => rfl
inductive Ends (X : Tables) : Play G α → α → Prop
  | ret a : Ends X (.ret a) a
  | ora {z k a} : Ends X (k (X.ora z)) a → Ends X (.ask (.inl (.ora z)) k) a
  | fn {f k a} : Ends X (k (X.call f)) a → Ends X (.ask (.inl (.fn f)) k) a
theorem Ends.bind {p : Play G α} {f : α → Play G β} {a b} (h : Ends X p a) (u : Ends X (f a) b) : Ends X (p.bind f) b := by
  induction h with
  | ret a => exact u
  | ora _ ih => exact .ora (ih u)
  | fn _ ih => exact .fn (ih u)
def Evals (X : Tables) (q : ByteBlame.Coordinator G α) (a : α) : Prop := ∀ s, Ends X (q s) (a, s)
theorem evals_pure (a : α) : Evals X (pure a : ByteBlame.Coordinator G α) a := fun _ => .ret _
theorem Evals.bind {q : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} {a b} (h : Evals X q a) (u : Evals X (f a) b) :
    Evals X (q >>= f) b := fun s => (h s).bind (u s)
theorem Evals.map {q : ByteBlame.Coordinator G α} {a} (f : α → β) (h : Evals X q a) : Evals X (f <$> q) (f a) := fun s => (h s).bind (.ret _)
theorem evals_gAt (w y) : Evals X (ByteBlame.gAt (G := G) w y) (X.gOf w y) := fun _ => .fn (.ret _)
theorem evals_hashAt (w y) : Evals X (ByteBlame.hashAt (G := G) w y) (X.hashed w y) := Evals.map _ fun _ => .fn (.ret _)
theorem Along.skip {R : List Point → α → δ → Prop} {E' : δ → Prop} {p : Play G α} {q : Play G β} {g : β → Play G δ} {b}
    (h : Ends X q b) (u : Along X Halts F E' R log p (g b)) : Along X Halts F E' R log p (q.bind g) := by
  induction h with
  | ret a => exact u
  | ora _ ih => exact .ora' (ih u)
  | fn _ ih => exact .fn' (ih u)
theorem Along.run {R : List Point → γ → β → Prop} {E : γ → Prop} {p : Orc α} {f : α → Play G γ} {q : Play G β} {l a} (h : Runs X p l a)
    (u : Along X Halts E F' R (l ++ log) (f a) q) : Along X Halts E F' R log ((Orc.play p).bind f) q := by
  induction h generalizing log with
  | ret a => exact u
  | draw _ ih => exact ih u
  | @ask z k l a _ ih =>
    rw [List.append_assoc] at u
    cases z with
    | inl z => exact .ora (ih u)
    | inr f => exact .fn (ih u)

theorem Along.own {R : List Point → γ → β → Prop} {E : γ → Prop} {p : Play G α} {f : α → Play G γ} {q : Play G β} {a} (h : Ends X p a)
    (u : ∀ l, log <:+ l → Along X Halts E F' R l (f a) q) : Along X Halts E F' R log (p.bind f) q := by
  induction h generalizing log with
  | ret a => exact u _ List.suffix_rfl
  | ora _ ih => exact .ora (ih fun l s => u l ((List.suffix_cons _ _).trans s))
  | fn _ ih => exact .fn (ih fun l s => u l ((List.suffix_cons _ _).trans s))
theorem Along.refl (p : Play G α) : Along X Halts (fun _ => False) (fun _ => False) (fun _ a b => a = b) log p p := by
  induction p generalizing log with
  | ret a => exact .ret rfl
  | draw d k ih => exact .draw fun r => ih r
  | ask x k ih =>
    by_cases h : ∀ y, x = .inl y → y.isOra = false
    · exact .ask h fun r => ih r
    · push Not at h
      obtain ⟨y, rfl, h⟩ := h
      cases y with
      | ora z => exact .ora (.ora' (ih _))
      | fn f => exact .fn (.fn' (ih _))
      | _ => exact (h rfl).elim
theorem game_run (p : ByteBlame.Coordinator G α) (s) : (game p).run s = (p s).bind fun y => .ret (.ok y.1, y.2) := rfl
theorem game_bind (p : ByteBlame.Coordinator G α) (f : α → Host G β) (s) : (game p >>= f).run s = (p s).bind fun y => (f y.1).run y.2 :=
  LawfulMonad.bind_assoc (p s) _ _
theorem ofModel_bind (p : Mo α) (f : α → Host G β) (s) : (ofModel p >>= f).run s = (Orc.play p.run).bind fun y =>
      ((y.elim (throw Quit.broke) pure : Host G α) >>= f).run s := by
  rw [ofModel, LawfulMonad.bind_assoc, game_bind]; exact LawfulMonad.bind_assoc (m := Play G) _ _ _

def Trk (X : Tables) (log : List Point) (p : Host G α) (q : ByteBlame.Coordinator G β) (Q : List Point → α → β → Prop) : Prop :=
  ∀ s, Along X (Clash X) Off (fun _ => False) (fun l x y => x.2 = y.2 ∧ ∃ a, x.1 = .ok a ∧ Q l a y.1) log (p.run s) (q s)
variable {Q : List Point → α → β → Prop} {Q' : List Point → γ → δ → Prop}
theorem trk_off {q : ByteBlame.Coordinator G β} : Trk X log (throw Quit.off : Host G α) q Q := fun _ => .free (.inl rfl)
theorem trk_pure {a b} (h : Q log a b) : Trk X log (pure a : Host G α) (pure b) Q := fun _ => .ret ⟨rfl, a, rfl, h⟩
theorem Trk.bind {p : Host G α} {q : ByteBlame.Coordinator G β} {f : α → Host G γ} {g : β → ByteBlame.Coordinator G δ} (h : Trk X log p q Q)
    (u : ∀ l a b, log <:+ l → Q l a b → Trk X l (f a) (g b) Q') : Trk X log (p >>= f) (q >>= g) Q' := fun s =>
  Along.bind (h s) (by rintro l ⟨x, s⟩ ⟨b, s'⟩ hl ⟨rfl, a, rfl, hq⟩; exact u l a b hl hq s)
    (by rintro ⟨x, s⟩ (rfl | rfl); exacts [⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inr rfl⟩]) fun _ h => h.elim
theorem Trk.mono {p : Host G α} {q : ByteBlame.Coordinator G β} {Q₁ : List Point → α → β → Prop} (h : Trk X log p q Q)
    (u : ∀ l a b, log <:+ l → Q l a b → Q₁ l a b) : Trk X log p q Q₁ := by
  simpa using h.bind (f := pure) (g := pure) fun l a b hl hq => trk_pure (u l a b hl hq)
theorem Trk.skip {p : Host G α} {q : ByteBlame.Coordinator G γ} {g : γ → ByteBlame.Coordinator G β} {c} (h : Evals X q c) (u : Trk X log p (g c) Q) :
    Trk X log p (q >>= g) Q := fun s => Along.skip (h s) (u s)
theorem Trk.call {p : Mo γ} {f : γ → Host G α} {q : ByteBlame.Coordinator G β} {l c} (h : Runs X p.run l (some c))
    (u : Trk X (l ++ log) (f c) q Q) : Trk X log (ofModel p >>= f) q Q := fun s => by
  rw [ofModel_bind]; exact Along.run h (u s)
theorem Trk.own {p : ByteBlame.Coordinator G γ} {f : γ → Host G α} {q : ByteBlame.Coordinator G β} {c} (h : Evals X p c)
    (u : ∀ l, log <:+ l → Trk X l (f c) q Q) : Trk X log (game p >>= f) q Q := fun s => by
  rw [game_bind]; exact Along.own (h s) fun l hl => u l hl s
theorem trk_game (p : ByteBlame.Coordinator G α) : Trk X log (game p) p fun _ a b => a = b := fun s => by
  have := Along.bind (f := fun y => (.ret (.ok y.1, y.2) : Play G (Except Quit α × _))) (g := .ret) (E := Off) (E' := fun _ => False)
    (R' := fun l x y => x.2 = y.2 ∧ ∃ a, x.1 = .ok a ∧ a = y.1) (Along.refl (X := X) (Halts := Clash X) (log := log) (p s))
    (by rintro l a _ _ rfl; exact .ret ⟨rfl, _, rfl, rfl⟩) (fun _ h => h.elim) fun _ h => h.elim
  rwa [show (p s).bind .ret = p s from bind_pure (p s), ← game_run] at this
theorem Clash.mono {l : List Point} (h : Clash X log) (u : log ⊆ l) : Clash X l := by
  obtain ⟨y, y', n, h⟩ := h
  exact ⟨y, y', n, h.imp (fun h => ⟨u h.1, u h.2.1, h.2.2⟩) (.imp (fun h => ⟨u h.1, u h.2.1, h.2.2⟩) fun h => ⟨u h.1, u h.2.1, h.2.2⟩)⟩
end Refine.MoulinMajorityFull.Coordinator
