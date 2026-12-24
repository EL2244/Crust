import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.LinkFindGuessBase
import MoulinHelped.Proof.LinkMachActs
import MoulinHelped.Proof.Packed.SizeForms
open Common.Hop Moulin.Proof.Box MoulinMajority.Linking
noncomputable section
namespace MoulinHelped.Linking.Tell
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
variable {G : Setup} {β : Type} (k : Kit G) (s : HiddenStore G)

def keyCell (c : ℕ) (p : Bytes) : Cell := .own (2, c, label "key", p)
def Seen (B : Bytes → Prop) (z : Cell) : Prop := ∀ c p, z = keyCell c p → c ∈ s.disclosed.map (·.1) ∨ B p
variable {B : Bytes → Prop}
theorem seen_pub (f : Fun) : Guess.Only (Seen s B) (call (Cell.pub f) : Sh _) := ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
theorem seen_own {x : Place} (h : ∀ c p, x = (2, c, label "key", p) → c ∈ s.disclosed.map (·.1) ∨ B p) : Guess.Only (Seen s B) (s.own x) := by
  unfold HiddenStore.own; split
  · exact ⟨fun c p e => h c p (Cell.own.inj e), fun _ => trivial⟩
  · exact ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  · exact ⟨fun c p e => h c p (Cell.own.inj e), fun _ => trivial⟩
theorem seen_ask (f : Fun) : Guess.Only (Seen s B) (s.ask f) := by
  rcases f with y | ⟨w, y⟩ | _
  · exact seen_pub s _
  · simp only [HiddenStore.ask]; split
    · rename_i x e
      exact seen_own s fun c p u => .inl (by cases u; exact List.mem_map_of_mem (List.mem_of_find?_eq_some e))
    · exact seen_pub s _
  · exact seen_pub s _
theorem seen_prf {kind : Fin 3} (h : kind ≠ 2) (e w y) : Guess.Only (Seen s B) (HiddenStore.prfAt kind e w y) := by
  cases e
  · exact ⟨fun _ _ u => (h (congrArg (·.1) (Cell.own.inj u))).elim, fun _ => trivial⟩
  · exact seen_pub s _
theorem seen_g (e) {w : String} (y) (h : label w = label "key" → B (encode y)) : Guess.Only (Seen s B) (s.gAt e w y) := by
  cases e
  · exact seen_own s fun c p u => .inr (by
      obtain ⟨-, -, u1, u2⟩ : _ ∧ _ ∧ label w = label "key" ∧ encode y = p := by simpa only [Prod.mk.injEq] using u
      exact u2 ▸ h u1)
  · exact seen_ask s (.g _ _)
theorem seen_draws (x h) : Guess.Only (Seen s B) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · trivial
  · split_ifs with u
    · exact (seen_own s fun c p e => .inl (by subst e; exact u.2)).map _
    · exact fun _ => trivial
def Briefs (x : SecretCall G) (p : Bytes) : Prop := ∃ n y, x = .commitHash n true y ∧ p = encode y
theorem seen_plain (x : SecretCall G) : Guess.Only (Seen s (Briefs x)) (plain k s x) := by
  cases x with
  | ask f => exact (seen_ask s f).map _
  | hash y => exact (seen_pub s _).map _
  | hedge | source | seed => trivial
  | nonce | wideMask => exact fun _ => trivial
  | enc h =>
    rcases h with h | h
    · simp only [plain, HiddenStore.answer]; split_ifs
      exacts [fun _ => trivial, trivial]
    · exact fun _ => trivial
  | pair h ct n x y =>
    simp only [plain, HiddenStore.answer]; refine .map _ ?_; split
    · exact (seen_prf s (by decide) _ _ _).bind fun _ => (seen_prf s (by decide) _ _ _).bind fun _ => trivial
    · trivial
  | outside h ct y => exact (seen_prf s (by decide) _ _ _).map _
  | run n y =>
    simp only [plain, HiddenStore.answer]; refine .map _ ?_; split
    · exact (seen_prf s (by decide) _ _ _).map _
    · trivial
  | tag n y => exact (seen_prf s (by decide) _ _ _).map _
  | check n y τ =>
    simp only [plain, HiddenStore.answer]; split_ifs
    exacts [trivial, (seen_prf s (by decide) _ _ _).map _]
  | commitHash n key y =>
    cases key
    · exact (seen_g s _ _ fun u => absurd u (by decide +kernel)).map _
    · exact (seen_g s _ _ fun _ => ⟨n, y, rfl, rfl⟩).map _
  | onlinePad n y h =>
    simp only [plain, HiddenStore.answer]; cases s.pairs.getD n (.inr [])
    exacts [seen_draws s _ _, (seen_prf s (by decide) _ _ _).map _]
  | draws n x =>
    simp only [plain, HiddenStore.answer]; cases x.input
    · trivial
    · cases s.names.getD n (.inr [])
      exacts [seen_draws s _ _, (seen_ask s (.g _ _)).map _]
  | dither n y r =>
    simp only [plain, HiddenStore.answer]; split_ifs
    · exact fun _ => trivial
    · exact (Guess.Only.each fun _ => seen_g s _ _ fun u => absurd u (by decide +kernel)).map _
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [plain, HiddenStore.answer]; cases e : x.input with
      | none => trivial
      | some y =>
        cases s.names.getD n (.inr [])
        · refine .map _ ⟨fun c p u => ?_, fun _ => trivial⟩
          have q : label y.1 = label "key" := congrArg (·.2.2.1) (Cell.own.inj u)
          obtain ⟨u, b, i, j⟩ := x
          cases u <;> cases b <;> cases e <;> exact absurd q (by dsimp only; decide +kernel)
        · exact (seen_ask s (.g _ _)).map _
    · exact (seen_prf s (by decide) _ _ _).map _
  | disclose n l =>
    simp only [plain, HiddenStore.answer]; split
    · trivial
    · refine .map _ ?_; cases s.disclosed.lookup _
      exacts [fun _ => trivial, trivial]
theorem leaves_any {Z : Type} {V : Z → Type} (p : Prog Z V β) : Leaves (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem leaves_same {Z : Type} {V : Z → Type} {γ : Type} {P : γ → Prop} (p : Prog Z V β) {f : β → γ} (h : ∀ b, P (f b)) : Leaves P (f <$> p) :=
  leaves_bind (leaves_any p) fun b _ => h b
theorem shown_draws (x h) : Leaves (fun r => s.disclosed ⊆ r.2.disclosed) (s.draws x h) := by
  unfold HiddenStore.draws; split
  · exact fun _ m => m
  · split_ifs <;> exact leaves_same _ fun _ _ m => m
theorem shown_plain (x : SecretCall G) : Leaves (fun r => s.disclosed ⊆ r.2.disclosed) (plain k s x) := by
  cases x with
  | hedge | source | seed => exact fun _ m => m
  | enc h =>
    rcases h with h | h
    · simp only [plain, HiddenStore.answer]; split_ifs
      exacts [leaves_same _ fun _ _ m => m, fun _ m => m]
    · exact leaves_same _ fun _ _ m => m
  | pair h ct n x y =>
    simp only [plain, HiddenStore.answer]; refine leaves_bind (P := fun s' => s.disclosed ⊆ s'.disclosed) ?_ fun _ u => u; split
    · exact leaves_bind (leaves_any _) fun _ _ => leaves_bind (leaves_any _) fun _ _ _ m => m
    · show s.disclosed ⊆ _; split_ifs <;> exact fun _ m => m
  | run n y =>
    simp only [plain, HiddenStore.answer]; refine leaves_bind (P := fun s' => s.disclosed ⊆ s'.disclosed) ?_ fun _ u => u; split
    · exact leaves_same _ fun _ _ m => m
    · exact fun _ m => m
  | check n y τ =>
    simp only [plain, HiddenStore.answer]; split_ifs
    exacts [fun _ m => m, leaves_same _ fun _ _ m => m]
  | onlinePad n y h =>
    simp only [plain, HiddenStore.answer]; cases s.pairs.getD n (.inr [])
    exacts [shown_draws s _ _, leaves_same _ fun _ _ m => m]
  | draws n x =>
    simp only [plain, HiddenStore.answer]; cases x.input
    · exact fun _ m => m
    · cases s.names.getD n (.inr [])
      exacts [shown_draws s _ _, leaves_same _ fun _ _ m => m]
  | dither n y r => simp only [plain, HiddenStore.answer]; split_ifs <;> exact leaves_same _ fun _ _ m => m
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [plain, HiddenStore.answer]; cases x.input
      exacts [fun _ m => m, leaves_same _ fun _ _ m => m]
    · exact leaves_same _ fun _ _ m => m
  | disclose n l =>
    simp only [plain, HiddenStore.answer]; split
    · exact fun _ m => m
    · exact leaves_same _ fun _ => List.subset_append_left ..
  | _ => exact leaves_same _ fun _ _ m => m
abbrev Tb := Tab (Two Ora.Ans Cell.Ans)
abbrev lw := laws Ora.law Cell.law
def Known (B : Bytes → Prop) (s : HiddenStore G) (T : Tb) : Prop := ∀ c p, T (.inr (keyCell c p)) ≠ none → c ∈ s.disclosed.map (·.1) ∨ B p
def Allowed (B : Bytes → Prop) : StepCall G ⊕ SecretCall G → Prop | .inl _ => True | .inr x => ∀ p, Briefs x p → B p
theorem only_any {Z : Type} {V : Z → Type} (p : Prog Z V β) : Guess.Only (fun _ => True) p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ⟨trivial, ih⟩
theorem known_low (y : StepCall G ⊕ SecretCall G) (σ : GameState G × HiddenStore G × Log) (T : Tb) (a : Allowed B y) (j : Known B σ.2.1 T) :
    Lz lw (low k y σ) T fun r => Known B r.2.2.1 := by
  rcases y with x | x
  · refine .map fun r m c p u => ?_
    have o : Guess.Only (fun z : Ora ⊕ Cell => z.isLeft) (onOra (x.answer σ.1)) := (only_any _).via fun _ _ => ⟨rfl, fun _ => trivial⟩
    exact (o.table r m _ u).elim (j c p) nofun
  · refine .map fun r m c p u => ?_
    have o : Guess.Only (fun z : Ora ⊕ Cell => ∀ c p, z = .inr (keyCell c p) → c ∈ σ.2.1.disclosed.map (·.1) ∨ Briefs x p)
        (onCell (noted k (plain k) x σ.2)) :=
      ((seen_plain k σ.2.1 x).map _).via fun z h => ⟨fun c p e => h c p (Sum.inr.inj e), fun _ => trivial⟩
    have l : Leaves (fun r => σ.2.1.disclosed ⊆ r.2.1.disclosed) (onCell (noted k (plain k) x σ.2)) := by
      have : Leaves (fun r => σ.2.1.disclosed ⊆ r.2.1.disclosed) (noted k (plain k) x σ.2) := leaves_bind (shown_plain k σ.2.1 x) fun _ u => u
      revert this; unfold onCell; generalize noted k (plain k) x σ.2 = q
      induction q with
      | ret => exact id
      | draw _ _ ih => exact fun h b => ih b (h b)
      | ask _ _ ih => exact fun h b => ih b (h b)
    have sub := List.map_subset (·.1) (Lz.leaves (ν := lw) l T r m)
    exact (o.table r m _ u).elim (fun v => (j c p v).imp_left (sub ·)) fun v => (v c p rfl).imp (sub ·) (a p)
theorem only_mono {Q α : Type} {R : Q → Type} {P P' : Q → Prop} {p : Prog Q R α} (h : Mch.Only P p) (u : ∀ x, P x → P' x) : Mch.Only P' p := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b => ih b (h b)
  | ask x _ ih => exact ⟨u x h.1, fun y => ih y (h.2 y)⟩
theorem allowed_inner {p : Low G β} (h : Mch.Only Mch.Inner p) : Mch.Only (Allowed B) p := only_mono h fun
  | .inl _, _ => trivial
  | .inr _, u => by rintro _ ⟨_, _, rfl, -⟩; cases u
theorem allowed_answer (x : Vault G) (h : ∀ y ok, x = .sec y ok → ∀ p, Briefs y p → B p) : Mch.Only (Allowed B) (x.answer false) := by
  have bare (y : StepCall G) : Mch.Only (Allowed B) (bare y) := ⟨trivial, fun _ => trivial⟩
  have pads (l : Link G) : Mch.Only (Allowed B) (l.pads false) :=
    allowed_inner (only_map _ (only_mapM fun _ => only_seq (only_map _ (only_safely rfl)) (only_safely rfl)))
  cases x with
  | ora | start | sign => exact bare _
  | count | look => exact only_map _ (bare _)
  | sec y ok => exact ⟨h y ok rfl, fun _ => trivial⟩
  | audit l b => exact allowed_inner (only_seeds _ l _ _)
  | abort l =>
    simp only [Vault.answer]; split
    · refine only_bind (bare _) fun y => ?_
      split
      · exact allowed_inner (only_seq (only_map _ (only_seeds _ l _ _)) (only_keys _ l _))
      · trivial
    · trivial
  | step l r p =>
    simp only [Vault.answer]; cases l.runBelow
    · refine only_bind (allowed_inner (only_mapM fun j => only_seq (only_map _ (only_arc l _ _ _)) (only_arc l _ _ _))) fun _ => ?_
      have last (c : Prop) [Decidable c] (f : MoulinMajority.Vals → Low G (Response G)) (u : ∀ v, Mch.Only (Allowed B) (f v)) :
          Mch.Only (Allowed B) (if c then safely .wideMask >>= f else pure 0 >>= f) :=
        only_ite (only_bind (allowed_inner (only_safely rfl)) u) (only_bind (only_pure _) u)
      exact only_ite (only_bind (allowed_inner (only_mapM fun _ => only_safely rfl)) fun _ => last _ _ fun _ => bare _)
        (only_bind (only_pure _) fun _ => last _ _ fun _ => bare _)
    · exact only_ite (only_bind (pads l) fun _ => bare _) (bare _)
  | fastSign l c ts msg => exact only_bind (pads l) fun _ => bare _
  | peek => exact bare _
  | owed l => exact allowed_inner (only_repad _ l)
end MoulinHelped.Linking.Tell
