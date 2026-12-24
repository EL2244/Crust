import Rime.Counted.Proof.Chain.Tool
import Rime.Counted.Proof.Flat
open Cost Rime.Counted.Library.Programs Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends pieces)
open scoped ENNReal
variable {x : Caps} {I Q α β I' Q' α' I'' Q'' α'' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V' : Z' → Type}

theorem skips_mono {a b : Q → Bool} (h : ∀ z, b z → a z) : ∀ {p : Prog Q R β}, Skips a p → Skips b p
  | .ret _, _ => trivial | .draw _ _, u => fun c hc => skips_mono h (u c hc)
  | .ask z _, u => Skips.ask.2 ⟨fun e => (Skips.ask.1 u).1 (h z e), fun r => skips_mono h ((Skips.ask.1 u).2 r)⟩
theorem skips_call {a : Q → Bool} {z : Q} (h : ¬ a z) : Skips a (call (R := R) z) := Skips.ask.2 ⟨h, fun _ => trivial⟩
theorem skips_through {a : Q → Bool} {b : Z → Bool} {b' : Z' → Bool} {route : (z : Z) → Prog Z' V' (V z)}
    (h : ∀ z, ¬ b z → Skips b' (route z)) {p : Prog (Q ⊕ Z) (Two R V) β} (u : Skips (Sum.elim a b) p) :
    Skips (Sum.elim a b') (p.via (through route)) :=
  u.via fun | .inl _, e => skips_call e | .inr z, e => Skips.via (bad' := Sum.elim a b') (fun _ e => skips_call e) (h z e)
theorem skips_limited {L : Layer I R α I' R' α'} {o N d} {a : Q' ⊕ L.Z → Bool} {z s} (h : ∀ s, Skips a (L.host z s)) :
    Skips a ((limited L o N d).host z s) := by
  dsimp only [limited]
  split_ifs
  exacts [(h _).map _, (h _).map _, trivial]
def marks (m : Merges x V) (z : Z) : Bool := turns (m.at' z)
abbrev two (m : Merges x V) (m' : Merges x V') : Merges x (Two V V') := inferInstance
abbrev noM : Merges x Nothing := inferInstance
abbrev idM : Merges x (Piece.Ans x.L) := inferInstance
theorem marks_two (m : Merges x V) (m' : Merges x V') : marks (two m m') = Sum.elim (marks m) (marks m') := funext fun z => by cases z <;> rfl
def Still (X : Chain x I' R' α') (m : Merges x X.V) (a : Q' → Bool) : Prop := ∀ i, Skips (Sum.elim a (marks m)) (X.first i)
theorem Still.comp {X : Chain x I' R' α'} {m a} (h : Still X m a) {L : Layer I' R' α' I'' R'' α''} {m' : Merges x L.V}
    (h' : ∀ i, Skips (Sum.elim (fun _ => true) (marks m')) (L.first i))
    (g : ∀ z s, ¬ a z → Skips (Sum.elim (fun _ => true) (marks m')) (L.host z s)) : Still (X.comp L) (two m m') fun _ => true :=
  fun i => (marks_two m m').symm ▸ Skips.first h h' g i
theorem Still.below {X : Chain x I' R' α'} {m} (h : Still X m fun _ => true) {L : Layer I' R' α' I'' R'' α''} {m' : Merges x L.V}
    (h' : ∀ i, Mute (L.first i)) : Still (X.comp L) (two m m') fun _ => true :=
  h.comp (fun i => .mute (h' i)) fun _ _ e => absurd rfl e
theorem Still.merged {X : Chain x I' R' α'} {m} (h : Still X m fun _ => true) (i : I') :
    Skips (Sum.elim (fun _ => true) turns) ((Counted.merged x X (m := m)).first i) := by
  rw [split_first]
  refine skips_through (fun z e => ?_) (h i)
  exact Skips.ask.2 ⟨e, fun _ => trivial⟩

def notHost : Keygen.Op x.T → Bool | .own _ .host => false | _ => true
def notSeed : Ora x.T ⊕ Cell x.G → Bool | .inr (.seed _ .host) => false | _ => true
theorem still_up (r : ℕ) : Still (upChain x r) (two noM noM) notHost := fun i => by
  refine (marks_two (x := x) noM noM).symm ▸ Skips.first (a := fun _ => true) (L := sendL x) (L' := upperL x r) (fun _ => trivial)
    (fun _ => Skips.map _ ?_) (fun _ _ e => absurd rfl e) i
  refine Skips.via (bad := notHost) (fun _ e => ?_) (Skips.bind (fun _ => ?_) (Skips.each fun j => ?_))
  · exact skips_call e
  · trivial
  split_ifs
  exacts [Skips.ask.2 ⟨Bool.false_ne_true, fun _ => trivial⟩, trivial]
theorem answer_host (lv : ℕ) (i s) : Skips notSeed (Keygen.answer (T := x.T) x.U x.dl lv (.own i .host) s) := by
  change Skips _ (refuse (T := x.T) x.U x.dl lv s _)
  unfold refuse
  split_ifs
  exacts [trivial, Skips.ask.2 ⟨Bool.false_ne_true, fun _ => trivial⟩]
theorem way_seed (spare : Bool) : ∀ z, ¬ notSeed z → Skips turns (boxWay x spare z)
  | .inr (.seed _ .host), _ => Skips.ask.2 ⟨Bool.false_ne_true, fun _ => trivial⟩
theorem host_only {z : Keygen.Op x.T} (h : ¬ notHost z) : ∃ i, z = .own i .host := by
  unfold notHost at h
  split at h
  exacts [⟨_, rfl⟩, absurd rfl h]
theorem still_box {r : ℕ} {L : Layer Unit (Keygen.Op.Reply (T := x.T)) (Option Dealt.Output) I' R' α'} {b : L.Z → Bool}
    {route : (z : L.Z) → Own x (L.V z)} (way : ∀ z, ¬ b z → Skips turns (route z)) (first : ∀ i, Mute (L.first i))
    (host : ∀ i s, Skips (Sum.elim (fun _ => true) b) (L.host (.own i .host) s)) {o N d} :
    Still ((upChain x r).comp (limited (split L (Piece.law x.L) route) o N d)) (two (two noM noM) idM) fun _ => true :=
  (still_up r).comp (fun i => Skips.map _ ((split_first (L := L) i).symm ▸ skips_through way (.mute (first i)))) fun z s e => by
    obtain ⟨i, rfl⟩ := host_only e
    exact skips_limited fun s => (split_host (L := L) _ s).symm ▸ skips_through way (host i s)
theorem side_seed {p : Keygen.Low x.T β} (h : Skips notSeed p) :
    Skips (Sum.elim (fun _ => true) notSeed) (kemSide (R := R) p) :=
  Skips.via (bad' := Sum.elim (fun _ => true) notSeed) (fun _ e => skips_call e) h
theorem still_kem (r j : ℕ) (m : Fin x.W.qRun) : Still (kemChain x r j m) inferInstance fun _ => true :=
  (still_box (L := toKem x.T (Model.claim x.weak) x.U x.dl) (way_seed false) (fun _ _ => trivial) fun i s => by
    refine Skips.via (bad := Sum.elim (fun _ => true) notSeed) (g := toPairing) ?_ (side_seed (answer_host 3 i s))
    exact fun | .inl _, e => absurd rfl e | .inr _, e => skips_call e).below (L := pairL x j m) (m' := idM) fun _ => trivial
theorem still_prf (r : ℕ) (j : HiddenKey x.G) : Still (prfChain x r j) inferInstance fun _ => true :=
  (still_box (L := toPrf x.T (Model.claim x.weak) x.U x.dl) (way_seed false) (fun _ _ => trivial) fun i s => by
    refine Skips.via (g := toRandom) ?_ (answer_host 10 i s)
    exact fun | .inr (.seed _ .host), _ => skips_call Bool.false_ne_true).below (L := randL x j) (m' := idM) fun _ _ => trivial
theorem still_lat (r : ℕ) : Still (latChain x r) (two (two (two (two noM noM) idM) idM) noM) fun _ => true :=
  ((still_box (L := bottom x.T x.U x.dl) (way_seed true) (fun _ _ => trivial) fun i s =>
    Skips.map _ (side_seed (answer_host 13 i s.1))).below (L := sumsL x) (m' := idM) fun _ _ => trivial).below (L := idealL x) (m' := noM)
    fun _ _ => trivial
theorem still_key (r : ℕ) : Still (keyChain x r) inferInstance fun _ => true :=
  (still_lat r).below (L := keyL x) (m' := idM) fun _ _ => trivial
theorem still_sis (r : ℕ) : Still (sisChain x r) inferInstance fun _ => true :=
  (still_lat r).below (L := sisL x) (m' := noM) fun _ _ => trivial

theorem relabel_short (h : ∀ xi, Skips Shake.long (x.S.key xi)) (vk) :
    Skips (Sum.elim (Sum.elim Shake.long fun _ => true) fun _ => false) ((relabel x.C x.S).first vk) := by
  refine Skips.map _ (Skips.via (bad := Shake.long) (fun _ e => ?_) (Skips.each fun j => ?_))
  · exact Skips.ask.2 ⟨e, fun _ => trivial⟩
  beta_reduce
  cases (vk j).map _
  exacts [trivial, (h _).map _]
end Rime.Counted
