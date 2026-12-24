import Rime.Estimates.Repair.Proof.Game.Top
import Rime.Estimates.Repair.Proof.JoinAll
import Rime.Estimates.Repair.Statement.Bytes
import Rime.Proof.Game.MassMark
open Common.Hop Rime.Encoding Rime.Estimates.Repair.Encoding
noncomputable section
namespace Rime.Estimates.Repair.Plain.Bytes
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Model (Until rareAt rareAt_mass head_of)
variable {G : Setting} {T : Signer G}
theorem reads (C : Whole.Coding T) (pre : C.w.pre = "rime/flags-65/") (z : Ora T) : (∀ r, ¬ Zero z r) ∨
    ∃ x, z = .h x ∧ ∀ o : B C.L, Zero z (C.reading (Whole.stream o) z) → o ∈ rareAt G C.L (C.code z) := by
  rcases z with x | _ | _ | _
  · cases x
    case pad p =>
      refine .inr ⟨_, rfl, fun o ⟨k, a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, Encoding.input, frame, ascii, le64_length]; decide)]
      refine head_of (m := 32) (fun i _ => ?_) le_rfl
      have e := congrFun b i
      simp only [Whole.Coding.reading, Encoding.read, a] at e; exact e
    case dealDraw a x =>
      cases x <;> try exact .inl fun _ => id
      refine .inr ⟨_, rfl, fun o b => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, Encoding.input, frame, ascii, le64_length, dealParts, pre]; decide)]
      exact head_of (m := 48) (fun i _ => congrFun b i) (by omega)
    case image V i si =>
      refine .inr ⟨_, rfl, fun o ⟨k, b⟩ => ?_⟩
      rw [rareAt, if_pos (by simp [Whole.Coding.code, Encoding.input, frame, ascii, le64_length, le16, pre]; decide)]
      exact ⟨⟨k, k.2.trans_le (List.length_filter_le ..)⟩, b⟩
    case box a b =>
      refine .inr ⟨_, rfl, fun o ⟨a, b⟩ => ?_⟩
      rw [rareAt, if_neg (by simp [Whole.Coding.code, Encoding.input, frame, ascii, le64_length]; decide)]
      exact head_of b (by omega)
    all_goals exact .inl fun _ => id
  all_goals exact .inl fun _ => id
def seen : Whole.Hash → Bool | .o _ => true | .a _ => false
def rareIn (G : Setting) (L : ℕ) : (z : Whole.Hash) → Set (z.Ans L) | .o y => rareAt G L y | .a _ => ∅
theorem text_one (C : Whole.Coding T) (z : Ora T) : Law.Calls seen (C.text z) 1 := by
  cases z <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem text_few (C : Whole.Coding T) {β : Type} {p : X T β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls seen (p.via C.text) n := by simpa using calls_via (k := 1) h fun z => by simpa using text_one C z
def seen' : Wide.Spot ⊕ Whole.Hash → Bool | .inr z => seen z | .inl _ => false
def rareIn' (G : Setting) (L : ℕ) : (z : Wide.Spot ⊕ Whole.Hash) → Set (Wide.With (Whole.Hash.Ans L) z)
  | .inr z => rareIn G L z | .inl _ => ∅
theorem wide_few (C : Whole.Coding T) {β : Type} {p : Prog Whole.Hash (Whole.Hash.Ans C.L) β} {n : ℕ} (h : Law.Calls seen p n) :
    Law.Calls seen' (p.via (Wide.bytes C)) n := by
  refine Law.calls_mono (calls_via (k := 1) h fun z => ?_) (by omega)
  cases z
  · exact ⟨le_rfl, fun _ => trivial⟩
  · next rho =>
    refine Law.calls_mono (calls_each (k := 6) (n := 5 * 0) (f := fun r => each 5 fun s =>
      (fun x => Wide.intt (Wide.rej x)) <$> Wide.shake (rho, r, s)) fun _ => calls_each fun _ => ?_) (by omega)
    exact ⟨le_rfl, fun _ => trivial⟩
variable [M : Caps] {C' ld w} (fit : Keygen.Fit T C' ld w) (C : Whole.Coding T) (pre : C.w.pre = "rime/flags-65/")
include fit pre in
theorem near (whole x s) (h : ¬ x.isOra) :
    Until (fun z r => seen z ∧ r ∈ rareIn G C.L z) (Whole.answer C whole x s) (onBytes C whole x s) := by
  cases x with
  | hash z => exact (h rfl).elim
  | send x ok =>
    exact Until.via (fun z => (reads C pre z).imp_right fun ⟨x, e, u⟩ => by
      subst e; exact ⟨.o (C.code (.h x)), fun o => C.reading (Whole.stream o) (.h x), rfl, fun o b => ⟨rfl, u o b⟩⟩)
      (alike fit.sound fit.pos fit.wide x s)
include fit in
theorem step_few (whole x s) (h : ¬ x.isOra) : Law.Calls seen (Whole.answer C whole x s) (100 * (G.width + 1) ^ 2 + w) := by
  cases x with
  | hash z => exact (h rfl).elim
  | send x ok => exact text_few C (Moves.Seed.cost_answer fit x s)
theorem first_few : Law.Calls seen ((raise ((Repair.game T .weak).first ())).via C.text) (100 * (G.width + 1) ^ 2 + w) :=
  text_few C ((raise_lower (opening T)).symm ▸ calls_opening w)
theorem last_few (c a s) : Law.Calls seen ((raise ((Repair.game T c).last a s)).via C.text) (100 * (G.width + 1) ^ 2 + w) :=
  text_few C (Law.calls_mono ((raise_lower (Moves.Seed.ending T c a s)).symm ▸ Moves.Seed.cost_ending c a s) (by nlinarith))
open Rime.Estimates.Bound
theorem rare : Rare := fun ρ hl W C' ld _ f _ w hw => by
  intro C c v N
  have fit := Bound.fitFlags hl f
  have few : (pieceSets (Masked.setting ρ W)).length ≤ 256 := (parts_length _).trans ((row_caps ρ hl).2.2.1.trans (by norm_num))
  have l : 64 + 4416 * (pieceSets (Masked.setting ρ W)).length ≤ C.L := by
    show _ ≤ 256 + 4416 * (pieceSets (Masked.setting ρ W)).length + _ + _; omega
  have k : ∀ z : Whole.Hash, Countable (z.Ans C.L) := fun | .o _ => inferInstance | .a _ => inferInstance
  have k' : ∀ z, Countable (Wide.With (Whole.Hash.Ans C.L) z) := fun | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr z => k z
  refine ⟨fun whole A b n => swap_le (watch := seen) (rare := rareIn _ C.L) (fun | .o y, _ => rareAt_mass few l y | .a _, e => nomatch e)
    (fun | .hash _, _, _ => rfl | .send .., _, e => nomatch e) (near fit C hw.2.2 whole)
    (fun | .hash (.o y), _ => ⟨.o y, _, fun _ => rfl⟩ | .hash (.a y), _ => ⟨.a y, id, fun _ => rfl⟩ | .send .., e => nomatch e)
    (first_few C) (step_few fit C whole) (last_few C c) b n, fun A b n => ?_⟩
  refine swap_le (V := Wide.With (Whole.Hash.Ans C.L)) (watch := seen') (rare := rareIn' (Masked.setting ρ W) C.L)
    (fun | .inr (.o y), _ => rareAt_mass few l y | .inr (.a _), e => nomatch e | .inl _, e => nomatch e)
    (fun | .x _, _, _ => rfl | .send (.hash _) _, _, _ => rfl | .send (.send ..) _, _, e => nomatch e) (fun x s h => ?_)
    (fun | .x p, _ => ⟨.inl p, id, fun _ => rfl⟩ | .send (.hash (.o y)) _, _ => ⟨.inr (.o y), _, fun _ => rfl⟩
         | .send (.hash (.a y)) h, _ => (h y rfl).elim | .send (.send ..) _, e => nomatch e) ?_ (fun x s h => ?_) (fun a s => ?_) b n
  · rcases x with p | ⟨x, ok⟩
    · exact (h rfl).elim
    change Until _ ((raise (lower (Whole.answer C false x s))).via _) ((raise (lower (onBytes C false x s))).via _)
    rw [raise_lower, raise_lower]
    exact Until.via (fun | .o y => .inr ⟨.inr (.o y), id, rfl, fun _ b => b⟩ | .a _ => .inl fun _ b => nomatch b.1) (near fit C hw.2.2 false x s h)
  · exact wide_few C ((raise_lower _).symm ▸ first_few C)
  · rcases x with p | ⟨x, ok⟩
    · exact (h rfl).elim
    exact wide_few C ((raise_lower (Whole.answer C false x s)).symm ▸ step_few fit C false x s h)
  · exact wide_few C ((raise_lower _).symm ▸ last_few C c a s)
theorem through {p} (t : Wide.Through p) : Through p :=
  ⟨fun ρ hl W C' ld x f ok w A v N hw a n c => ((rare ρ hl W C' ld x f ok w hw c v N).2 A a.2 n).trans
      (add_le_add (((t.2.1 ρ hl W C' ld x f ok).2 w A v N hw a n).1 c) le_rfl),
    fun ρ hl W C' ld x f ok w A v N hw a n c => ((rare ρ hl W C' ld x f ok w hw c v N).2 A
      (let ⟨q, e, h⟩ := a; e ▸ (tools.meets _ _ _ _ _).1 A q h) n).trans
      (add_le_add (((t.2.2.1 ρ hl W C' ld x f ok).2 w A v N hw a n).1 c) le_rfl),
    fun ρ hl W C' ld x f ok w A v N hw a n c => ((rare ρ hl W C' ld x f ok w hw c v N).2 A
      (let ⟨F, q, d, h, e, e', m⟩ := a; e ▸ e' ▸ (tools.meets _ _ _ _ _).2 F q d h m) n).trans
      (add_le_add (((t.2.2.2.1 ρ hl W C' ld x f ok).2 w A v N hw a n).1 c) le_rfl)⟩
/-- The bounds on both hashes for the game with the specification's checks. -/
theorem claims : Claims := ⟨rare, fun _ _ _ _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, through Join.proved.2.1, through Join.proved.2.2.2.2.2.2.1,
  Join.proved.2.1.2.2.2.2, Join.proved.2.2.2.2.2.2.1.2.2.2.2⟩
end Rime.Estimates.Repair.Plain.Bytes
