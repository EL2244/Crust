import MoulinMajority.Sealed.Identify.Proof.FindSplitEarly
import MoulinMajority.Proof.Packed.BoundWiden
/-! # The logs at the end of each path -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Find (Good2)
variable {fair : Fair D} {dec : Reader G} {m : Held G} {L : Trace G}
/-- An empty finding comes with a good entry. -/
def Backed (fair : Fair D) (m : Held G) (f : Finding G) : Prop :=
  ¬ f.Nonempty → ∀ o, G.Ok → Oracular fair o → Refusing fair → ∃ d ∈ m.shown, Good o d
theorem Backed.grow {m' : Held G} {f} (u : Backed fair m f) (e : m.shown ⊆ m'.shown) : Backed fair m' f :=
  fun n o a b c => (u n o a b c).imp fun _ z => ⟨e z.1, z.2⟩
theorem batch_rule (pub) (S : List (Party G)) (i key K n N) (z : Search G) (logs : Logs m L L.length) (lt : L.length < N)
    (few : Find.Few (.batch S.toFinset key K : Task G)) (hi : i ∈ (Task.batch S.toFinset key K).signers) (one : G.Ok → ∃ j ∈ S, j ∉ G.corrupt) :
    Gives fair (batch (D := D) dec pub S i key K n) m L fun y m' L' => (Logs m' L' L'.length ∧ L'.length ≤ N) ∧ m.shown ⊆ m'.shown ∧
      ∀ f ∈ y.1, Good2 f ∧ Backed fair m' f := by
  unfold batch; dsimp only
  refine (Keeps.hear rfl).then fun a m₁ _ s₁ e₁ => Keeps.then (Keeps.modify (by exact fun _ => ⟨rfl, rfl⟩)) fun _ m₂ _ s₂ e₂ =>
    (keeps_gather _ rfl _ _).then fun w m₃ said s₃ e₃ => ?_
  have l₃ := logs.same (s₃.trans (s₂.trans s₁)) (e₃.trans (e₂.trans e₁)) le_rfl
  have k₃ : m.shown ⊆ m₃.shown := by rewrite [e₃, e₂, e₁]; exact List.Subset.refl _
  refine Gives.ite (fun some => ?_) fun some => ?_
  · exact .pure ⟨⟨l₃, lt.le⟩, k₃, fun f u => by cases u; exact ⟨sorted_good _ _ _ _, fun n => absurd some n⟩⟩
  have ok (hG : G.Ok) (r : Refusing fair) : (Task.batch S.toFinset key K).Ok := by
    by_contra bad
    obtain ⟨j, mj, cj⟩ := one hG
    have mj' : j ∈ (Task.batch S.toFinset key K).parties := List.mem_toFinset.2 mj
    have : w j = .nothing := (said j (mem_sdiff.2 ⟨mj', cj⟩)).elim id fun ⟨y, fy, e⟩ => e.trans (r _ _ _ _ y fy bad)
    exact some (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨(mem_sort _).2 mj', by rw [this]⟩)))))
  refine (Keeps.point _).then fun e m₄ _ s₄ e₄ => (Keeps.point _).then fun rid m₅ _ s₅ e₅ => (Keeps.point _).then fun th m₆ _ s₆ e₆ => ?_
  have l₆ := l₃.same (s₆.trans (s₅.trans s₄)) (e₆.trans (e₅.trans e₄)) le_rfl
  refine Gives.bind (Gives.mono (early_rule (i := i) (m := m) key N _ _ _ m₆ L ?_ ⟨rfl, fun n y pos u => ?_⟩ (.inl ⟨rfl, l₆, lt⟩) (by rw [e₆, e₅, e₄]; exact k₃)) ?_)
  · obtain ⟨k, e, -⟩ := Find.member_first (Task.batch S.toFinset key K) i
    have nil (q : PreCommit G (PrepResult G)) : q.after [] = q := by cases q <;> rfl
    rw [e]; exact (nil _).symm
  · have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega
  rintro (f | ⟨κ, h, x⟩) m₇ L₇ ⟨l₇, k₇, found⟩
  · refine .pure ⟨l₇, k₇, fun _ u => ?_⟩
    cases u
    refine ⟨(found f rfl).1, fun n o hG k r => ?_⟩
    obtain ⟨d, md, e, b, why, clean⟩ := (found f rfl).2 n
    exact ⟨d, md, (clean o k).good ⟨fun _ => .quiet, fun _ => ∅, ∅, 0, key, 0, none, false, z⟩ hG (e ▸ ⟨ok hG r, _, _, _, rfl⟩) (e ▸ few) (e ▸ hi) (e ▸ b) (e ▸ why)⟩
  dsimp only
  refine (keeps_late _ _ _ _ _ _ _).then fun y m₈ u s₈ e₈ => ?_
  have close {y : Option (Finding G) × Bool} {m₉ : Held G} (u : ∀ f ∈ y.1, Solid f) (s₉ : m₉.salts = m₈.salts) (e₉ : m₉.shown = m₈.shown) :
      (Logs m₉ L₇ L₇.length ∧ L₇.length ≤ N) ∧ m.shown ⊆ m₉.shown ∧ ∀ f ∈ y.1, Good2 f ∧ Backed fair m₉ f :=
    ⟨⟨l₇.1.same (s₉.trans s₈) (e₉.trans e₈) le_rfl, l₇.2⟩, by rw [e₉, e₈]; exact k₇, fun f k => ⟨(u f k).2, fun n => absurd (u f k).1 n⟩⟩
  split
  · exact (keeps_phases _ _ _ _ _ m₈ L₇).mono fun y m₉ _ ⟨u, s₉, e₉, l⟩ => l ▸ close u s₉ e₉
  · refine .pure (close (fun f k => u f ?_) rfl rfl)
    rcases y with g | g <;> cases k
    rfl
theorem lifetime_rule (pub key K) (n : ℕ) : ∀ (p : Selector G) m L, (∀ e ∈ p.disputes, #e ≤ 2) → Logs m L L.length →
    Gives fair (lifetime (D := D) dec pub key K n p) m L fun y m' L' => (Logs m' L' L'.length ∧ L'.length ≤ L.length + n) ∧ m.shown ⊆ m'.shown ∧
      ∀ x ∈ y.2, Backed fair m' x.2 := by
  induction n with
  | zero => exact fun p m L _ logs => .pure ⟨⟨logs, le_rfl⟩, List.Subset.refl _, nofun⟩
  | succ n ih =>
    intro p m L hp logs
    rw [lifetime]
    refine (Keeps.hear rfl).then fun a m₁ _ s₁ e₁ => ?_
    have l₁ := logs.same s₁ e₁ le_rfl
    split
    swap; · exact .pure ⟨⟨l₁, by omega⟩, e₁ ▸ List.Subset.refl _, nofun⟩
    rename_i p' i W pk
    have hp' : ∀ e ∈ p'.disputes, #e ≤ 2 := by have := Find.pick_pairs key.committee p a.search; rw [pk] at this; rw [this]; exact hp
    obtain ⟨pre, nd, pw, -⟩ := MoulinMajority.Packed.Bound.pick_prefix (ρ := key.committee) (p := p) (z := a.search) (W := i :: W) (by rw [pk])
    rw [pk] at pre nd pw
    refine .bind ((batch_rule pub _ i key _ n (L.length + 1) a.search l₁ (by omega) (Find.few_widen p' (i :: W) key _)
      (by rw [MoulinMajority.Packed.Bound.widen_keepers _ key _ pre nd pw]; simp) fun hG => ?_).mono ?_)
    · obtain ⟨j, mj, cj⟩ := Find.pick_honest hG key.committee p hp a.search (l := i :: W) (by rw [pk]) (by simp)
      exact ⟨j, (MoulinMajority.Packed.Bound.widen_between _ pre).1.subset mj, cj⟩
    rintro ⟨y, signed⟩ m₂ L₂ ⟨⟨l₂, le₂⟩, k₂, u⟩
    refine .bind ((ih _ m₂ L₂ ?_ l₂).mono ?_)
    · have hp'' : ∀ e ∈ (if signed = true then { p' with failed := false } else p').disputes, #e ≤ 2 := by split_ifs <;> exact hp'
      cases y
      exacts [hp'', Find.note_pairs _ _ _ _ hp'' (u _ rfl).1]
    rintro ⟨q, l⟩ m₃ L₃ ⟨⟨l₃, le₃⟩, k₃, v⟩
    refine .pure ⟨⟨l₃, by omega⟩, List.Subset.trans (e₁ ▸ k₂) k₃, fun x mx => ?_⟩
    rcases List.mem_append.1 mx with mx | mx
    · cases y with
      | none => cases mx
      | some f => cases List.mem_singleton.1 mx; exact (u f rfl).2.grow k₃
    · exact v x mx
theorem serve_any {σ : Type} (act : Held G × Seen G V → σ → Prog (Threshold.Move (layered D)) Threshold.Move.Reply (Answer G × σ))
    (H : (x : Threshold.Move (layered D) ⊕ Held G × Seen G V) → σ → Opened D (Two Threshold.Move.Reply (fun _ => Answer G) x × σ))
    (a : ∀ x s, H (.inl x) s = .ask (.inl x) fun y => .ret (y, s)) (b : ∀ x s, H (.inr x) s = do
      let y ← (act x s).via fun m => .ask (.inl m) .ret
      x.2.salt.elim (pure y) fun u => .ask (.inr u) fun v => .ret ({ y.1 with salt := v }, y.2))
    {Q : (KeyInfo × Selector G × List (List (Party G) × Finding G)) × Held G → Trace G → Prop} {p : Code D _} (s : σ) (u : Walk fair p L Q) :
    Along fair (fun L y => Q y.1 L) (p.serve H s) L := by
  have := Walk.serve act p L s u
  convert this using 2
  funext x s
  rcases x with x | x
  exacts [a x s, b x s]
theorem opened_all (dec : Reader G) (B : Cheaters D) (n : ℕ) (z : Start D) :
    Along fair (fun L y => (Logs y.2 L L.length ∧ L.length ≤ n) ∧ ∀ x ∈ y.1.2.2.1, Backed fair y.2 x.2) (B.opened dec n z) [] := by
  refine Along.bind _ _ (Along.mono ?_ _ _ (serve_any B.act _ ?_ ?_ (Q := fun y L => (Logs y.2 L L.length ∧ L.length ≤ n) ∧ ∀ x ∈ y.1.2.2, Backed fair y.2 x.2) _ ?_))
  · exact fun _ _ u => u
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  refine Keeps.then (m := {}) (L := []) (Q := fun (y : KeyInfo × Selector G × List (List (Party G) × Finding G)) m' L =>
    (Logs m' L L.length ∧ L.length ≤ n) ∧ ∀ x ∈ y.2.2, Backed fair m' x.2) (Keeps.hear rfl) fun a m₁ _ s₁ e₁ => .bind ?_
  exact (lifetime_rule _ _ _ n {} m₁ [] nofun ⟨s₁, rfl, by rw [e₁]; exact nofun, by rw [e₁]; exact .nil, by rw [e₁]; exact nofun⟩).mono
    fun y m' L' u => .pure ⟨⟨u.1.1, by simpa using u.1.2⟩, u.2.2⟩
theorem opened_logs (dec : Reader G) (B : Cheaters D) (n : ℕ) (z : Start D) :
    Along fair (fun L y => Logs y.2 L L.length ∧ L.length ≤ n) (B.opened dec n z) [] := Along.mono (fun _ _ u => u.1) _ _ (opened_all dec B n z)
end MoulinMajority.Sealed.Identify.Split
