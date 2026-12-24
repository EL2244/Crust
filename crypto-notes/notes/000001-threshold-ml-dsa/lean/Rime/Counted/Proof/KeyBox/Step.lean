import Cost.Proof.StepOption
import Rime.Counted.Proof.KeyBox.Call
import Rime.Counted.Proof.KeyBox.Set
open Cost
noncomputable section
set_option linter.unusedSimpArgs false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ : Fees} {θ : Ghost x} {δ : ℝ≥0∞} {v w a : Val} {α β : Type} {b j k lv m n n' : ℕ} {c c' : Code} {s : Box' x.T}

abbrev Step (x : Caps) [_root_.Cost.Data α] [_root_.Cost.Data β] (p : Box' x.T → β → Act x.T (α × Box' x.T)) (ok : Fees → β → Prop) (P : Fees → α → Prop) (n : Price) (c : Code) : Prop :=
  ∀ E φ [Lends E x φ] (θ : Ghost x) δ a j s y t, j < 2 ^ 290 → ok φ y → boxAt a j s t →
    _root_.Cost.Ex E δ (lowPort θ φ) (pair (code y) t) (p s y).run (maybe (both (coded (P φ)) (boxAt a (j + 1)))) c (n.at φ)
variable {Q : Type} {R : Q → Type} {J : Port Q R} {P : α → Prop} {r : _root_.Cost.Rep α} {S S' : _root_.Cost.Rep (Box' x.T)}
theorem ex_map {p : Prog Q R α} {f : α → β} {r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c n) (h' : ∀ z : _root_.Cost.Held r, Ev E (pair v z.w) (f z.a) r' c' n') :
    _root_.Cost.Ex E δ J v (f <$> p) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.map (s := fun _ => r') (h := h) (h' := h')
theorem ex_seq {p : Prog Q R α} {f : α → Prog Q R β} {r' : _root_.Cost.Rep β} (h : _root_.Cost.Ex E δ J v p r c n) (h' : ∀ z : _root_.Cost.Held r, _root_.Cost.Ex E δ J (pair v z.w) (f z.a) r' c' n') :
    _root_.Cost.Ex E δ J v (p >>= f) r' (.comp c' (.pair .id c)) (n + n' + 3) := Ex.bind (f := fun _ => r') (h := h) (h' := h')
theorem ex_pure {y : α} (h : Ev E v y r c n) : _root_.Cost.Ex E δ J v (pure y : OptionT (Prog Q R) α).run (maybe r) (.pair (.num 1) c) (n + 3) := inferInstance
theorem ex_ite {P : Prop} {d : Decidable P} {p p' : OptionT (Prog Q R) α} {T c'' n''} (h : Ev E v P (sized b) c n) (h' : P → _root_.Cost.Ex E δ J v p.run T c' n')
    (h'' : ¬ P → _root_.Cost.Ex E δ J v p'.run T c'' n'') : _root_.Cost.Ex E δ J v (@ite _ P d p p').run T (.ite c c' c'') (n + max n' n'' + 1) :=
  ⟨Sim.test h (fun m l e => by rw [if_pos e]; exact (h' e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩)
    fun m l e => by rw [if_neg e]; exact (h'' e).out.mono fun _ _ _ g => ⟨g.1, by have := g.2; simp only; omega⟩⟩
theorem ev_unit {y : α} (h : Ev E v y r c n) : Ev E v ((), y) (both any r) (.pair (.num 0) c) (n + 2) :=
  (h.tag 0 (y := ((), y)) (r' := both any r) fun _ g => ⟨trivial, g⟩).le (by simp only [sizes]; omega)
instance (priority := 1200) [Lends E x φ] {i j : Party x.G} [h : Ev E v (sent i j).length (sized b) c n] : _root_.Cost.Up E v (sent i j).length 10 c n :=
  have := rowed E; ⟨h.upto (sent_le ..)⟩
theorem ev_both {y : α} {z : β} {r' : _root_.Cost.Rep β} (h : Ev E v y r c n) (h' : Ev E v z r' c' n') : Ev E v (y, z) (both r r') (.pair c c') (n + n' + 1) :=
  inferInstance
def once (y : β) (p : β → OptionT (Prog Q R) α) : OptionT (Prog Q R) α := p y
theorem ex_once {y : β} {r' : _root_.Cost.Rep β} {p : β → OptionT (Prog Q R) α} {T} (h : Ev E v y r' c n)
    (h' : ∀ z : _root_.Cost.Held r', z.a = y → _root_.Cost.Ex E δ J (pair v z.w) (p z.a).run T c' n') : _root_.Cost.Ex E δ J v (once y p).run T (.comp c' (.pair .id c)) (n + n' + 3) :=
  Ex.once (r := fun z u => r' z u ∧ z = y) (fun z => (p z).run) (h.as fun _ g => ⟨g, rfl⟩) fun z => h' ⟨z.a, z.w, z.ok.1⟩ z.ok.2
instance {y : β} {r' : _root_.Cost.Rep β} {p : β → OptionT (Prog Q R) α} {T} {f : _root_.Cost.Held r' → _root_.Cost.Rep (Option α)} [h : Ev E v y r' c n]
    [h' : ∀ z : _root_.Cost.Held r', _root_.Cost.Ex E δ J (pair v z.w) (p z.a).run (f z) c' n'] [e : Const f T] : _root_.Cost.Ex E δ J v (once y p).run T (.comp c' (.pair .id c)) (n + n' + 3) :=
  ex_once h fun z _ => congrFun e.out z ▸ h' z
theorem ex_pass {p : Prog Q R (Option (α × Box' x.T))} {r' : _root_.Cost.Rep α} (h : _root_.Cost.Ex E δ J v p (maybe (both r S)) c n) (l : n ≤ n') [u : _root_.Cost.Sub S S']
    (g : ∀ y w, r y w → r' y w := by exact fun _ _ e => ⟨e, trivial⟩) : _root_.Cost.Ex E δ J v p (maybe (both r' S')) c n' :=
  h.mono (maybe_mono fun _ _ e => ⟨g _ _ e.1, u.out _ _ e.2⟩) l
theorem ex_same [_root_.Cost.Data α] {p : Prog Q R (Option (α × Box' x.T))} (h : _root_.Cost.Ex E δ J v p (maybe (both r S)) c n) (l : n ≤ n') [u : _root_.Cost.Sub r exact] [u' : _root_.Cost.Sub S S']
    (g : ∀ y w, r y w → P y := by exact fun _ _ _ => trivial) : _root_.Cost.Ex E δ J v p (maybe (both (coded P) S')) c n' :=
  h.mono (maybe_mono fun _ _ e => ⟨⟨u.out _ _ e.1, g _ _ e.1⟩, u'.out _ _ e.2⟩) l
abbrev certCode (c d : Code) : Code := .comp (onSome .id (.num 0) (.pair (.num 1) (.pair (.comp d (.comp .fst .snd)) (.comp .snd .snd)))) c
theorem ex_cert [_root_.Cost.Data α] {p : Prog Q R (Option (α × Box' x.T))} {d : Code} (h : _root_.Cost.Ex E δ J v p (maybe (both r S)) c n) [t : Encodes r b d k] (l : n + k + 30 ≤ n')
    [u' : _root_.Cost.Sub S S'] (g : ∀ y w, r y w → P y := by exact fun _ _ _ => trivial) : _root_.Cost.Ex E δ J v p (maybe (both (coded P) S')) (certCode c d) n' :=
  (h.recode (n' := k + 29) fun z => (Ev.caseOption id (ev_id z.ok) evNone fun y =>
    have A : Ev E (pair z.w y.w) y.a.1 r (.comp .fst .snd) 3 := ⟨_, _, rfl, y.ok.1, le_rfl⟩
    have B : Ev E (pair z.w y.w) y.a.2 S (.comp .snd .snd) 3 := ⟨_, _, rfl, y.ok.2, le_rfl⟩
    (A.encoded.two B).tag 1 fun _ ⟨_, _, e, p, q⟩ => e ▸ ⟨rfl, ⟨p.1, g _ _ y.ok.1⟩, u'.out _ _ q⟩).le (by simp only [sizes]; omega)).mono (fun _ _ => id) (by omega)
abbrev refuseCode (c : Code) : Code := .ite (.ite (getCode 21 .snd) (.num 1) (getCode 22 .snd)) (.pair (.num 0) .snd)
  (.comp (onSome .snd (.pair (.num 0) (setCode 21 (.comp .snd .fst) (.num 1))) (.pair (.pair (.num 1) (.comp .fst .snd)) (.comp .snd .snd))) (.pair .id c))
theorem ex_refuse [_root_.Cost.Data α] {p : OptionT (Prog Q R) (α × Box' x.T)} {t : Val} (h : _root_.Cost.Ex E δ J (pair w t) p.run (maybe (both (coded P) (boxAt a j))) c n)
    (g : boxAt a j s t) : _root_.Cost.Ex E δ J (pair w t) (if s.lost ∨ s.won then pure (none, s) else
      (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) <$> p.run) (both (coded fun o => ∀ y ∈ o, P y) (boxAt a j))
      (refuseCode c) (n + 200) := by
  have : Has _ s t := ⟨g⟩
  have A : _root_.Cost.Ex E δ J (pair w t) (pure ((none : Option α), s)) (both (coded fun o => ∀ y ∈ o, P y) (boxAt a j)) (.pair (.num 0) .snd) 3 :=
    Ex.pure (h := ⟨_, _, rfl, ⟨⟨rfl, nofun⟩, g⟩, le_rfl⟩)
  have B := ex_map h (f := fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true }))
    (r' := both (coded fun o => ∀ y ∈ o, P y) (boxAt a j)) (fun z => Ev.caseOption
      (fun r => (r.map (·.1), (r.map (·.2)).getD { s with lost := true })) (ev_snd z.ok)
      ((show Ev E _ { s with lost := true } (boxAt a j) _ _ from inferInstance).tag 0 fun _ e => ⟨⟨rfl, nofun⟩, e⟩)
      (c'' := .pair (.pair (.num 1) (.comp .fst .snd)) (.comp .snd .snd)) (m'' := 10) fun y =>
        ⟨_, _, rfl, ⟨⟨congrArg (pair _) y.ok.1.1, fun _ e => Option.some.inj e ▸ y.ok.1.2⟩, y.ok.2⟩, le_rfl⟩)
  exact Ex.mono (Ex.iteAny (d := ⟨_⟩) (h' := A) (h'' := B)) (fun _ _ => id) (by simp only [sizes]; omega)

abbrev viewCode (k : ℕ) (d c : Code) : Code := .comp (.ite (ap .eq .fst (.num k)) (.pair (.num 1) d) (.num 0)) c
theorem ev_view [_root_.Cost.Data α] {y : α} {o : Option β} {r : _root_.Cost.Rep β} (k : ℕ) (d : Code) (h : Ev E v y (sized b) c n) {t : ℕ} (e : (code y).fst = num t)
    (l : t < 2 ^ 3) (no : t ≠ k → o = none) (yes : t = k → Ev E (code y) o (fun o u => ∃ z, o = some z ∧ r z u) d 5) (l' : k < 2 ^ 3 := by decide) :
    Ev E v o (maybe r) (viewCode k d c) (n + 30 + 1) := h.comp (by
  rintro _ ⟨rfl, -⟩
  have : Ev E (code y) t (sized 4) .fst 1 := ⟨_, _, rfl, ⟨e, e ▸ below_size l⟩, le_rfl⟩
  have : Ev E (code y) k (sized 4) (.num k) 4 := ⟨_, _, rfl, ⟨rfl, below_size l'⟩, below_size l'⟩
  exact ((show Ev E (code y) (t = k) _ _ _ from inferInstance).branch (fun _ => test_zero)
    (fun q => (yes q).tag 1 fun _ ⟨z, p, g⟩ => p ▸ ⟨rfl, g⟩) fun q => no q ▸ evNone).le (by simp only [sizes]; omega))
def runOf : SeedUse → Option Dig | .run V _ => some V | _ => none
def macOf : SeedUse → Option Dig | .mac V .. => some V | _ => none
def boxOf : SeedUse → Option Dig | .box V => some V | _ => none
def useTag : SeedUse → ℕ | .host => 0 | .run .. => 1 | .mac .. => 2 | .box _ => 3
def nameTag : DrawName x.G → ℕ | .nonce => 0 | .role => 1 | .kem => 2 | .sig => 3 | .m .. => 4
def partyOf : DrawName x.G → Option ℕ | .m j _ => some j | _ => none
def dealTag : Deal x.G → ℕ | .coin => 0 | .root => 1 | .seed _ => 2 | .opening _ => 3
def partOf : Deal x.G → Option (PieceSet x.G) | .seed C => some C | _ => none
section
variable {y : SeedUse} [h : Ev E v y (sized b) c n]
instance : Ev E v (runOf y) (maybe dig) (viewCode 1 (.comp .fst .snd) c) (n + 30 + 1) := ev_view 1 _ h (t := useTag y) (by cases y <;> rfl)
  (by cases y <;> simp [useTag]) (by cases y <;> simp [useTag, runOf]) (by cases y <;> first | (intro h; simp [useTag, nameTag, dealTag] at h; done) | exact fun _ => ⟨_, _, rfl, ⟨_, rfl, tight rfl⟩, by decide⟩)
instance : Ev E v (macOf y) (maybe dig) (viewCode 2 (.comp .fst .snd) c) (n + 30 + 1) := ev_view 2 _ h (t := useTag y) (by cases y <;> rfl)
  (by cases y <;> simp [useTag]) (by cases y <;> simp [useTag, macOf]) (by cases y <;> first | (intro h; simp [useTag, nameTag, dealTag] at h; done) | exact fun _ => ⟨_, _, rfl, ⟨_, rfl, tight rfl⟩, by decide⟩)
instance : Ev E v (boxOf y) (maybe dig) (viewCode 3 .snd c) (n + 30 + 1) := ev_view 3 _ h (t := useTag y) (by cases y <;> rfl)
  (by cases y <;> simp [useTag]) (by cases y <;> simp [useTag, boxOf]) (by cases y <;> first | (intro h; simp [useTag, nameTag, dealTag] at h; done) | exact fun _ => ⟨_, _, rfl, ⟨_, rfl, tight rfl⟩, by decide⟩)
end
instance {y : DrawName x.G} [h : Ev E v y (sized b) c n] : Ev E v (nameTag y) (sized 4) (.comp .fst c) (n + 1 + 1) :=
  h.comp fun _ e => e.1 ▸ ⟨_, _, rfl, by cases y <;> exact ⟨rfl, below_size (b := 3) (by simp [nameTag])⟩, le_rfl⟩
instance {y : Deal x.G} [h : Ev E v y (sized b) c n] : Ev E v (dealTag y) (sized 4) (.comp .fst c) (n + 1 + 1) :=
  h.comp fun _ e => e.1 ▸ ⟨_, _, rfl, by cases y <;> exact ⟨rfl, below_size (b := 3) (by simp [dealTag])⟩, le_rfl⟩
instance {y : DrawName x.G} [h : Ev E v y (sized b) c n] : Ev E v (partyOf y) (maybe (sized b)) (viewCode 4 (.comp .fst .snd) c) (n + 30 + 1) :=
  have z := h.size
  ev_view 4 _ h (t := nameTag y) (by cases y <;> rfl) (by cases y <;> simp [nameTag]) (by cases y <;> simp [nameTag, partyOf])
    (by cases y <;> first | (intro h; simp [useTag, nameTag, dealTag] at h; done) | exact fun _ => ⟨_, _, rfl, ⟨_, rfl, rfl, (le_pair (le_pair z).2).1⟩, by decide⟩)
instance [Lends E x φ] {y : Deal x.G} [h : Ev E v y (sized b) c n] : Ev E v (partOf y) (maybe (sized 6)) (viewCode 2 .snd c) (n + 30 + 1) :=
  ev_view 2 _ h (t := dealTag y) (by cases y <;> rfl) (by cases y <;> simp [dealTag]) (by cases y <;> simp [dealTag, partOf])
    (by cases y <;> first | (intro h; simp [useTag, nameTag, dealTag] at h; done) | exact fun _ => ⟨_, _, rfl, ⟨_, rfl, tight rfl⟩, by decide⟩)
theorem deal_size [F : Kem.Fair x] (y : Deal x.G) : (code y).size ≤ 530 := by
  have : Fact (x.ρ ∈ Rime.rows) := ⟨F.row⟩
  cases y <;> exact (size_pair (below_size (b := 2) (by decide)) (Small.out _)).trans (by decide)
end Rime.Counted.KeyBox
