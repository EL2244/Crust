import Cost.Proof.StepCase
import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Library.ShapeRec
import Rime.Counted.Proof.Outer.Base
open Cost Rime.Counted.Witness Rime.Model
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Outer
open Classical Finset Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample each)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans)
open Cost.Data (code)
open Rime.Counted.Library.Programs (atop port tuple)
open scoped ENNReal
open Rime.Model (Links)
open Function (update)
variable {x : Caps} {E : Library} {δ : ℝ≥0∞} {φ : Fees} {θ : Ghost x} {v w : Val} {c c' : Code} {n n' b j : ℕ}

abbrev Sending (x : Caps) := Prog (Rime.Call x.T ⊕ _root_.Empty) (Two Rime.Call.Reply Nothing)
abbrev Req (x : Caps) := Masked.Req x.ρ x.W
abbrev spots (j : ℕ) : _root_.Cost.Rep (ℕ × Dig → Option ℕ) := table (maybe (upto j))
def linkParts (s : Links) := (s.next, s.offered, s.committed, s.revealed)
abbrev linksAt (a₀ a₁ a₂ a₃ : ℕ) : _root_.Cost.Rep Links := via linkParts (_root_.Cost.both (upto a₀) (_root_.Cost.both (spots a₁) (_root_.Cost.both (spots a₂) (spots a₃))))
abbrev links (j : ℕ) : _root_.Cost.Rep Links := linksAt j j j j
instance {ρ a f g h} [e : Ev E v (a, f, g, h) (_root_.Cost.both (upto j) ρ) c n] : Ev E v (⟨a, f, g, h⟩ : Links) (via linkParts (_root_.Cost.both (upto j) ρ)) c n :=
  e.as fun _ => id
theorem links_of {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ} {s : Links} (h : linksAt a₀ a₁ a₂ a₃ s w) (h₀ : a₀ ≤ b₀ := by omega) (h₁ : a₁ ≤ b₁ := by omega)
    (h₂ : a₂ ≤ b₂ := by omega) (h₃ : a₃ ≤ b₃ := by omega) : linksAt b₀ b₁ b₂ b₃ s w :=
  have up {a b : ℕ} (e : a ≤ b) {f u} (h : spots a f u) : spots b f u := fun k => maybe_mono (fun _ _ g => ⟨g.1, g.2.trans e⟩) (h k)
  ⟨⟨h.1.1, h.1.2.trans h₀⟩, up h₁ h.2.1, up h₂ h.2.2.1, up h₃ h.2.2.2⟩
def request (m l : ℕ) (y : Req x) : Sending x (Option y.Rep) := .ask (.inl (.request m l y)) .ret
instance {m l : ℕ} {y : Req x} [a : Fact ((_root_.Cost.Data.code (5, m, y)).size ≤ φ.β)] [Ev E v l (upto j) c' n'] [k : Fact (j < 2 ^ 290)]
    [h : Ev E v (whole (5, m, l, y)) (sized b) c n] :
    _root_.Cost.Ex (α := no_index (Option y.Rep)) E δ (atop E (callPort θ φ)) v (request m l y) (sized (2 ^ 23 - 2 ^ 17)) (.comp .ask c) (n + φ.β + φ.req + 471) := by
  have hl : l < 2 ^ 290 := (Ev.most ‹_›).trans_lt k.out
  have hs : (_root_.Cost.Data.code (5, m, l, y)).size ≤ φ.β + 400 := by
    have := Nat.size_le.2 hl; have := a.out
    simp only [size_pair, size_nat] at *; omega
  exact (ex_down (U := callPort θ φ) (s := φ.β + 400) (z := .request m l y) h fun w e =>
    ⟨⟨w, rfl, ⟨⟨e.1, e.1 ▸ hs⟩, hl.trans (by norm_num)⟩, iff_of_false (by rw [e.1]; exact fun h => by cases h) nofun⟩, e.1 ▸ hs⟩).mono (fun _ _ => id)
    (by simp only [callPort, port]; omega)
instance : Ev E v (.offer : Req x) (sized 3) (.pair (.num 0) (.num 0)) 3 := Ev.by rfl ⟨rfl, by decide⟩
def dig (d : Dig) : Dig := d
instance {d : Dig} [h : WantCode E v d b c n] : Ev E v (dig d) (sized 514) c n := h.out.as fun _ e => ⟨e.1, e.1 ▸ (b_size d).le⟩
abbrev Spots := ℕ × Dig → Option ℕ
abbrev inParts (b j a₁ a₂ a₃ : ℕ) : _root_.Cost.Rep (ℕ × ℕ × Spots × Spots × Spots) :=
  _root_.Cost.both (sized b) (_root_.Cost.both (upto j) (_root_.Cost.both (spots a₁) (_root_.Cost.both (spots a₂) (spots a₃))))
def fresh (x : Caps) (z : ℕ × ℕ × Spots × Spots × Spots) : Sending x (Option Dig × Links) :=
  request z.1 z.2.1 (.offer : Req x) >>= fun r : Option Dig => pure (r.map dig, r.elim ⟨z.2.1 + 1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩ fun hd =>
    ⟨z.2.1 + 1, update z.2.2.1 (z.1, dig hd) (some z.2.1), z.2.2.2.1, z.2.2.2.2⟩)
theorem fresh_made : Made 200 fun c => ∀ (x : Caps) E δ φ (θ : Ghost x) j a₁ a₂ a₃ z w [Fact (j < 2 ^ 290)]
    [Fact ((_root_.Cost.Data.code (5, z.1, (.offer : Req x))).size ≤ φ.β)], inParts φ.β j a₁ a₂ a₃ z w → _root_.Cost.Ex E δ (atop E (callPort θ φ)) w (fresh x z)
      (_root_.Cost.both (maybe (sized 514)) (linksAt (j + 1) (max a₁ j) a₂ a₃)) c (3 * φ.β + φ.req + 2000) := by
  apply Exists.intro; refine ⟨fun x E δ φ θ j a₁ a₂ a₃ z w _ _ e => ?_, ?_⟩
  · have : Has _ z w := ⟨e⟩
    have := wd_le (Fact.out : j < 2 ^ 290)
    unfold fresh
    refine Ex.mono inferInstance (fun y u g => ⟨g.1, links_of g.2⟩) ?_
    simp only [wd_small]; omega
  · exact Sized.out.trans (by decide +kernel)
instance {z a₁ a₂ a₃} [h : Ev E v z (inParts φ.β j a₁ a₂ a₃) c n] [Fact (j < 2 ^ 290)] [Fact ((_root_.Cost.Data.code (5, z.1, (.offer : Req x))).size ≤ φ.β)] :
    _root_.Cost.Ex E δ (atop E (callPort θ φ)) v (fresh x z) (_root_.Cost.both (maybe (sized 514)) (linksAt (j + 1) (max a₁ j) a₂ a₃)) (.comp fresh_made.code c)
                  (n + (3 * φ.β + φ.req + 2000) + 1) := Ex.from h fun w e => fresh_made.spec x E δ φ θ j _ _ _ z w e

variable (m : ℕ) (s : Links)
def onCommit (hd : Dig) (salt : Key) : Sending x (Option (Dig × Masked.Wraps x.ρ × Dig) × Links) :=
  (s.offered (m, hd)).elim (pure (whole none, s)) fun l => request m l (.commit hd salt : Req x) >>= fun r : Option (Dig × Masked.Wraps x.ρ × Dig) =>
    r.elim (pure (whole none, ⟨s.next, update s.offered (m, hd) none, s.committed, s.revealed⟩)) fun y =>
      fresh x (m, s.next, update s.offered (m, hd) none, update s.committed (m, hd) (some l), s.revealed) >>= fun o =>
        pure (whole (o.1.map fun hd' => (dig y.1, y.2.1, hd')), o.2)
def onReveal (hd : Dig) (y : Req x) : Sending x (Option y.Rep × Links) :=
  (s.committed (m, hd)).elim (pure (whole none, s)) fun l => (fun r => (r, if r.isSome then
    ⟨s.next, s.offered, s.committed, update s.revealed (m, hd) (some l)⟩ else s)) <$> request m l y
def onSign (hd : Dig) (y : Req x) : Sending x (Option y.Rep × Links) :=
  (s.revealed (m, hd)).elim (pure (whole none, s)) fun l => (·, s) <$> request m l y
theorem host_offer : (send x).host (.inr (.request m .offer)) s = fresh x (m, s.next, s.offered, s.committed, s.revealed) := by
  refine congrArg _ (funext fun r => ?_); cases r <;> rfl
theorem host_commit (hd salt) : (send x).host (.inr (.request m (.commit hd salt))) s = onCommit m s hd salt := by
  simp only [send, relay, onCommit]
  cases s.offered (m, hd) with
  | none => rfl
  | some l =>
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => rfl
    | some y => refine congrArg _ (funext fun r => ?_); cases r <;> rfl
theorem host_reveal (hd S cms sum ctx msg) :
    (send x).host (.inr (.request m (.reveal hd S cms sum ctx msg))) s = onReveal m s hd (.reveal hd S cms sum ctx msg) := by
  simp only [send, relay, onReveal]; cases s.committed (m, hd) <;> rfl
theorem host_sign (hd sd) : (send x).host (.inr (.request m (.sign hd sd))) s = onSign m s hd (.sign hd sd) := by
  simp only [send, relay, onSign]; cases s.revealed (m, hd) <;> rfl
variable {m s}
instance {ρ} [h : Ev E v s (via linkParts ρ) c n] : Ev E v (linkParts s) ρ c n := h.as fun _ => id
instance {r} [h : Ev E v (linkParts s).1 r c n] : Ev E v s.next r c n := h
instance {r} [h : Ev E v (linkParts s).2.1 r c n] : Ev E v s.offered r c n := h
instance {r} [h : Ev E v (linkParts s).2.2.1 r c n] : Ev E v s.committed r c n := h
instance {r} [h : Ev E v (linkParts s).2.2.2 r c n] : Ev E v s.revealed r c n := h
abbrev asked (m : ℕ) (y : Req x) (t : Val) : Val := pair (pair (num 1) (_root_.Cost.Data.code (5, m, y))) t
abbrev given (j : ℕ) (y : Req x) : _root_.Cost.Rep (Option y.Rep × Links) := _root_.Cost.both (sized (2 ^ 23 - 2 ^ 16)) (links (j + 1))
theorem part_le {y : Req x} (h : (_root_.Cost.Data.code (5, m, y)).size ≤ φ.β) : sized φ.β m (_root_.Cost.Data.code m) ∧ sized φ.β y (_root_.Cost.Data.code y) ∧
    (_root_.Cost.Data.code (5, m, (.offer : Req x))).size ≤ φ.β := by
  have : (_root_.Cost.Data.code (.offer : Req x)).size ≤ (_root_.Cost.Data.code y).size := by
    cases y <;> exact Nat.succ_le_succ (Nat.add_le_add (Nat.le_add_left _ _) (size_pos _))
  simp only [size_pair] at *
  exact ⟨⟨rfl, by omega⟩, ⟨rfl, by omega⟩, by omega⟩
abbrev atM : Code := .comp .fst (.comp .snd (.comp .snd .fst))
abbrev atY : Code := .comp .snd (.comp .snd (.comp .snd .fst))
theorem commit_made : Made 600 fun c => ∀ (x : Caps) E δ φ (θ : Ghost x) j m hd salt s t, j < 2 ^ 290 → links j s t →
    (_root_.Cost.Data.code (5, m, (.commit hd salt : Req x))).size ≤ φ.β → _root_.Cost.Ex E δ (atop E (callPort θ φ)) (asked m (.commit hd salt : Req x) t)
      (onCommit m s hd salt) (given j (.commit hd salt)) c (10 * φ.β + 2 * φ.req + 6000) := by
  apply Exists.intro; refine ⟨fun x E δ φ θ j m hd salt s t hj e hb => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := part_le hb
    have := Fact.mk hj; have := Fact.mk hb; have := Fact.mk h3; have : Has _ s t := ⟨e⟩
    have := Var.by (v := asked m (.commit hd salt : Req x) t) (c := atM) (fun _ => rfl) h1
    have := Var.by (v := asked m (.commit hd salt : Req x) t) (c := atY) (fun _ => rfl) h2
    have := Var.by (v := asked m (.commit hd salt : Req x) t) (c := .comp .fst (.comp .snd atY)) (r := sized 514) (a := hd) (fun _ => rfl)
      ⟨rfl, (b_size hd).le⟩
    unfold onCommit
    refine Ex.mono inferInstance (fun y u g => ⟨sized_le (by norm_num) g.1, links_of g.2⟩) ?_
    simp only [wd_small]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem reveal_made : Made 300 fun c => ∀ (x : Caps) E δ φ (θ : Ghost x) j m hd (y : Req x) s t, j < 2 ^ 290 → links j s t →
    (_root_.Cost.Data.code (5, m, y)).size ≤ φ.β → (_root_.Cost.Data.code y).snd.fst = _root_.Cost.Data.code hd → _root_.Cost.Ex E δ (atop E (callPort θ φ)) (asked m y t)
      (onReveal m s hd y) (given j y) c (5 * φ.β + φ.req + 3000) := by
  apply Exists.intro; refine ⟨fun x E δ φ θ j m hd y s t hj e hb hh => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := part_le hb
    have := Fact.mk hj; have := Fact.mk hb; have : Has _ s t := ⟨e⟩
    have := Var.by (v := asked m y t) (c := atM) (fun _ => rfl) h1
    have := Var.by (v := asked m y t) (c := atY) (fun _ => rfl) h2
    have := Var.by (v := asked m y t) (c := .comp .fst (.comp .snd atY)) (r := sized 514) (a := hd) (fun _ => rfl)
      ⟨hh, (congrArg Val.size hh).trans_le (b_size hd).le⟩
    unfold onReveal
    refine Ex.mono inferInstance (fun y u g => ⟨sized_le (by norm_num) g.1, links_of g.2⟩) ?_
    simp only [wd_small]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem sign_made : Made 300 fun c => ∀ (x : Caps) E δ φ (θ : Ghost x) j m hd (y : Req x) s t, j < 2 ^ 290 → links j s t →
    (_root_.Cost.Data.code (5, m, y)).size ≤ φ.β → (_root_.Cost.Data.code y).snd.fst = _root_.Cost.Data.code hd → _root_.Cost.Ex E δ (atop E (callPort θ φ)) (asked m y t)
      (onSign m s hd y) (given j y) c (3 * φ.β + φ.req + 2000) := by
  apply Exists.intro; refine ⟨fun x E δ φ θ j m hd y s t hj e hb hh => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := part_le hb
    have := Fact.mk hj; have := Fact.mk hb; have : Has _ s t := ⟨e⟩
    have := Var.by (v := asked m y t) (c := atM) (fun _ => rfl) h1
    have := Var.by (v := asked m y t) (c := atY) (fun _ => rfl) h2
    have := Var.by (v := asked m y t) (c := .comp .fst (.comp .snd atY)) (r := sized 514) (a := hd) (fun _ => rfl)
      ⟨hh, (congrArg Val.size hh).trans_le (b_size hd).le⟩
    unfold onSign
    refine Ex.mono inferInstance (fun y u g => ⟨sized_le (by norm_num) g.1, links_of g.2⟩) ?_
    simp only [wd_small]; omega
  · exact Sized.out.trans (by decide +kernel)
end Rime.Counted.Outer
