import MoulinMajority.Sealed.Identify.Proof.SureEarly
import MoulinMajority.Sealed.Identify.Proof.SureLate
/-! # One batch, and all batches -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Packed
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
theorem True'.grow {y : Finding G} {m' : Held G} (u : True' t y m) (le : Le m m') : True' t y m' := Finding.Sound.grow u (union_subset_union_right le.2.1)
theorem Traced.keep {m' : Held G} (u : Traced w m z) (a : z'.2 = z.2) (b : m'.shown = m.shown) : Traced w m' z' := by unfold Traced; rw [a, b]; exact u
theorem some_honest (hG : G.Ok) {S key k} (ok : (Task.batch (G := G) S key k).Ok) : ∃ j ∈ S, j ∉ G.corrupt := by
  by_contra! u
  have := card_le_card fun j m => mem_inter.2 ⟨ok.1 m, u j m⟩
  have h₁ := (hG.2 key.committee).2.1
  have h₂ : 3 ≤ G.threshold key.committee := ((hG.2 key.committee).2.2.resolve_left (ok.2.1.mono ok.1).ne_empty).1
  have h₃ := ok.2.2
  change #S ≤ #(G.members key.committee ∩ G.corrupt) at this
  change G.threshold key.committee ≤ #S ∧ _ at h₃
  unfold Setup.f at h₁
  omega
theorem kept_of_admits (b : Base w z) {S key K j} (a : Admits j (w.st j).1 (.batch S key K)) : key ∈ w.pub.1 := by
  have u := a.2.2.2
  simp only [Sessions.share, State.share, if_pos a.2.2.1, Option.isSome_map, List.find?_isSome, decide_eq_true_eq, Prod.mk.injEq] at u
  obtain ⟨x, hx, -, rfl⟩ := u
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact b.kept ▸ List.mem_map.2 ⟨y, hy, by split <;> rfl⟩
theorem batch_rule (hG : G.Ok) (reads : Reads D dec) {S : List (Party G)} {key K i n} (ok : (Task.batch S.toFinset key K).Ok)
    (hi : i ∈ (Task.batch S.toFinset key K).signers) (b : Base w z) :
    Gives w.o (batch (D := D) dec w.pub.1 S i key K n) m z fun y m' z' => Clashed w m' ∨ (Traced w m z → Traced w m' z') ∧
      ∀ f ∈ y.1, True' (.batch S.toFinset key K) f m' ∨ Crooked w m' z' ∧ f = { misfit := f.misfit } := by
  rw [batch]
  refine Gives.bind (Gives.hear fun a z₁ fr => Gives.bind (Gives.modify ?_))
  have b₁ : Base w z₁ := base_steady.free fr b
  refine Gives.bind ((start_rule (t := .batch S.toFinset key K) (c := a.proc) (z := z₁) rfl b₁ fun j hj =>
    List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 hj, rfl⟩)).mono fun x m₂ z₂ ⟨b₂, le, eqm, tr, _, said⟩ => ?_)
  have keep : Traced w m z → Traced w m₂ z₂ := fun u => u.keep (tr.trans fr.trace) (by rw [eqm])
  dsimp only
  split
  · refine Gives.pure (.inr ⟨keep, fun f e => .inl ?_⟩)
    cases e
    obtain ⟨u, v⟩ := sorted_sound (m := m₂) (ρ := key.committee) (due := fun _ x => x matches .nonce _) (x := x) (Subset.refl (Task.batch S.toFinset key K).parties)
      fun j hj => (said j hj).imp_right fun ⟨u, e, _⟩ => .inr (by rw [e]; exact ⟨rfl, nofun, nofun⟩)
    exact u
  rename_i none
  have kept : key ∈ w.pub.1 := by
    obtain ⟨j, hj, hc⟩ := some_honest hG ok
    rcases said j (mem_sdiff.2 ⟨hj, hc⟩) with ⟨e, -⟩ | ⟨u, -, -, adm, -⟩
    exacts [absurd e (sorted_none none hj).1, kept_of_admits b adm]
  refine Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind (Gives.point (Gives.bind ?_))))))
  refine ((early_rule hG ⟨ok, _, _, _, rfl⟩ reads key hi _ _ ⟨a.source, _, 0⟩ _ m₂ z₂ b₂ (by generalize Plan.party _ _ _ = p; cases p <;> first | rfl | exact (PartySteps.after_nil _).symm) (.inl ⟨_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, fun j hj => ?_⟩)).and
    (spares_early m₂ z₂ b₂)).mono fun y m₃ z₃ ⟨u, b₃, _⟩ => ?_
  · exact funext fun j => by simp only [only]; split_ifs <;> rfl
  · rcases said j hj with ⟨e, -⟩ | ⟨u, e, -, adm, p⟩
    · exact absurd e (sorted_none none (mem_sdiff.1 hj).1).1
    · refine ⟨by rw [eqm]; exact List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_toFinset.1 (mem_sdiff.1 hj).1, rfl⟩), adm, p.trans ?_⟩
      simp only [only, if_pos (mem_sdiff.1 hj).1, e]
  rcases y with f | ⟨κ, h', x'⟩
  · exact Gives.pure (u.imp_right fun u => ⟨fun v => u.1 (keep v), fun _ e => by cases e; exact .inl u.2⟩)
  have sp := spares_rest (w := w) (t := .batch S.toFinset key K) (h := h') (dec := dec) (c := a.proc) (pub := w.pub.1) (i := i) (key := key) (n := n) (κ := κ) (x := x') m₃ z₃ b₃
  rcases u with u | ⟨tr', e', tied, valid, done, len⟩
  · exact sp.mono fun _ _ _ v => .inl (u.mono v.2.1)
  exact ((rest_rule hG rfl ok kept reads hi b₃ tied valid done len).and sp).mono fun _ _ _ ⟨u, v⟩ => u.imp_right fun u =>
    ⟨fun s => (tr' (keep s)).keep (v.2.2.2 rfl).1 (v.2.2.2 rfl).2, u⟩
/-- Each pair that the selector holds has two ends. -/
def Two (p : Selector G) : Prop := ∀ e ∈ p.disputes, #e = 2
theorem pick_disputes (ρ) (p : Selector G) (s : Search G) : (p.pick ρ s).1.disputes = p.disputes := by
  unfold Selector.pick; dsimp only
  generalize Option.filter _ _ = y
  cases y <;> (dsimp only [Option.elim]; split_ifs <;> rfl)
theorem pick_size' {ρ} {p : Selector G} {s : Search G} {S} (h : Two p) (hS : (p.pick ρ s).2 = some S) : G.threshold ρ ≤ #S.toFinset := by
  have nd := (Bound.pick_prefix hS).2.1.sublist (Bound.pick_prefix hS).1.sublist
  obtain ⟨j, U, -, hU, -, e⟩ := pick_spec hS
  set out := (p.prep ρ).outOf ρ s
  set whole := (apart (among (p.prep ρ).disputes out)).take j
  have h1 := ((s.least _ _).1 U hU).2
  have h2 := ends_card whole fun e he => h e (by
    rw [← prep_pairs ρ p]; exact (among_sublist _ _).subset ((apart_sublist _).subset (List.mem_of_mem_take he)))
  have h3 : whole.length ≤ j := List.length_take_le _ _
  have h4 := le_card_sdiff (out ∪ U ∪ whole.foldr (· ∪ ·) ∅) (G.members ρ)
  have h5 := card_union_le (out ∪ U) (whole.foldr (· ∪ ·) ∅)
  have h6 := card_union_le out U
  rw [List.toFinset_card_of_nodup nd, e]
  unfold MoulinMajority.places at h1
  split_ifs
  · rw [length_sort]; omega
  · rw [List.length_take, length_sort]; omega
/-- What holds of a failed set and its finding. -/
def Judged (w : World D) (ρ : ℕ) (m : Held G) (z : St D) (x : List (Party G) × Finding G) : Prop := (∀ i ∈ x.1, i ∈ G.members ρ) ∧
  ({ x.2 with misfit := none } : Finding G).Sound ρ G.corrupt (G.corrupt ∪ m.missed) x.1 ∧ (Crooked w m z ∨ x.2.Sound ρ G.corrupt (G.corrupt ∪ m.missed) x.1)
theorem life_rule (hG : G.Ok) (reads : Reads D dec) {key : KeyInfo} {k : ℕ} (hk : 4 ≤ k ∧ k ≤ 32 ∧ 4 ∣ k) (n : ℕ) {p : Selector G} (hz : Base w z) (hp : Two p) :
    Gives w.o (lifetime (D := D) dec w.pub.1 key k n p) m z fun y m' z' => Clashed w m' ∨ (Traced w m z → Traced w m' z') ∧
      Lived key.committee p y.2 y.1 ∧ ∀ x ∈ y.2, Judged w key.committee m' z' x := by
  induction n generalizing p z m with
  | zero => exact Gives.pure (.inr ⟨id, .stop p, nofun⟩)
  | succ n ih =>
    rw [lifetime]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have h₁ : Base w z₁ := base_steady.free hf hz
    have keep₁ : Traced w m z → Traced w m z₁ := fun u => u.keep hf.trace rfl
    change Gives w.o _ m z₁ _
    split
    · rename_i p₁ i W e
      have e1 : (p.pick key.committee a.search).1 = p₁ := congrArg Prod.fst e
      have e2 : (p.pick key.committee a.search).2 = some (i :: W) := congrArg Prod.snd e
      obtain ⟨hA, -, -, hon⟩ := Bound.pick_prefix e2
      have ok : (Task.batch (i :: W).toFinset key ((if p₁.failed then 4 else k : ℕ) : Size)).Ok :=
        ⟨fun j hj => hon j (hA.subset (List.mem_toFinset.1 hj)), ⟨i, by simp [Task.parties]⟩, pick_size' hp e2, by
          dsimp only; split_ifs
          exacts [⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, ⟨hk.1, hk.2.1, hk.2.2, .inl ⟨rfl, rfl⟩⟩]⟩
      subst e1
      obtain ⟨okw, keep, -⟩ := Bound.widen_task e2 ok
      obtain ⟨hWS, hSA⟩ := Bound.widen_between (ρ := key.committee) (p.pick key.committee a.search).1 hA
      generalize hw : (p.pick key.committee a.search).1.widen key.committee (i :: W) = sw at okw keep hWS hSA ⊢
      rcases sw with ⟨S, k', w'⟩
      dsimp only at okw keep hWS hSA ⊢
      have hi : i ∈ (Task.batch S.toFinset key ⟨if (p.pick key.committee a.search).1.failed then 4 else k, k', w'⟩).signers := by
        rw [keep]; exact List.mem_toFinset.2 List.mem_cons_self
      refine Gives.bind (((batch_rule hG reads okw hi h₁).and (spares_batch m z₁ h₁)).mono fun ⟨y, b⟩ m₂ z₂ ⟨h, h₂, _⟩ => ?_)
      rcases h with h | ⟨tr, h⟩
      · exact Gives.bind ((spares_lifetime m₂ z₂ h₂).mono fun _ _ _ v => Gives.pure (.inl (h.mono v.2.1)))
      have two : Two (p.after key.committee a.search b) := by cases b <;> exact fun e he => hp e (pick_disputes _ p a.search ▸ he)
      rcases y with _ | y
      · refine Gives.bind ((ih (p := p.after key.committee a.search b) h₂ two).mono fun r m₃ z₃ h₃ => Gives.pure ?_)
        exact h₃.imp_right fun h₃ => ⟨fun u => h₃.1 (tr (keep₁ u)), .well _ b h₃.2.1, h₃.2.2⟩
      · have hy : Judged w key.committee m₂ z₂ (if y.misfit.isSome then i :: W else S, y) := by
          have mem : ∀ j ∈ (if y.misfit.isSome then i :: W else S), j ∈ G.members key.committee := fun j hj => by
            split_ifs at hj; exacts [hon j (hA.subset hj), hon j (hSA.subset hj)]
          rcases h y rfl with h' | ⟨h', e⟩
          · have s : y.Sound key.committee G.corrupt (G.corrupt ∪ m₂.missed) (if y.misfit.isSome then i :: W else S) := by
              unfold True' at h'
              by_cases hm : y.misfit.isSome
              · rw [if_pos hm] at h' ⊢
                exact h'.congr (by rw [list_toFinset, Task.after_old, keep])
              · rw [if_neg hm] at h' ⊢
                exact h'.congr (sort_toFinset _ _)
            exact ⟨mem, ⟨s.1, s.2.1, s.2.2.1, nofun⟩, .inr s⟩
          · exact ⟨mem, by rw [e]; exact ⟨nofun, nofun, ⟨List.nodup_nil, nofun⟩, nofun⟩, .inl h'⟩
        have two' : Two ((p.after key.committee a.search b).note key.committee (i :: W) y) := fun e he => by
          rw [(note_fields _ _ _ _).2.1] at he
          exact (((foldl_addNew _ _).2 e).1 he).elim (two e) fun u => (hy.2.1.2.1 e u).1
        refine Gives.bind (((ih (p := (p.after key.committee a.search b).note key.committee (i :: W) y) h₂ two').and (spares_lifetime m₂ z₂ h₂)).mono
          fun r m₃ z₃ ⟨h₃, _, le, sp, _⟩ => Gives.pure ?_)
        refine h₃.imp_right fun h₃ => ⟨fun u => h₃.1 (tr (keep₁ u)), ?_, fun x hx => ?_⟩
        · have lv := Lived.fails (ρ := key.committee) a.search b e2 h₃.2.1
          rwa [hw] at lv
        rcases List.mem_cons.1 hx with rfl | hx
        · have g := union_subset_union_right (s := G.corrupt) le.2.1
          exact ⟨hy.1, hy.2.1.grow g, hy.2.2.imp (·.mono le sp) (·.grow g)⟩
        · exact h₃.2.2 x hx
    · exact Gives.pure (.inr ⟨keep₁, .stop p, nofun⟩)
end MoulinMajority.Sealed.Identify.Sure
