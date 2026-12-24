import LargeTables.Proof.Signer.Fixed
import LargeTables.Proof.Signer.Use.Records
import Common.Laws
import Common.Tools.Challenge

/-! # Code that keeps the rules of a monitor, and one act of the book -/
noncomputable section
namespace LargeTables.Signer.Using
open Common Common.KeyOnly Finset Function Classical Book
open MoulinTables (Name Item Position Fit firstAdmitted)
open MoulinCores (Chal)
variable {p : Profile} {α β γ : Type}

/-- Rules on the calls of the vault, with the answers of the hash and the replies that can occur. -/
structure Monitor (p : Profile) where
  σ : Type
  hashes : Bytes → Out → Prop
  allows : σ → Ask p → Prop
  next : σ → (x : Ask p) → x.Reply → σ → Prop
/-- Each call is allowed, and each result meets `P` with the last record. -/
def Abides (M : Monitor p) (P : α → M.σ → Prop) : Code p α → M.σ → Prop
  | .ret a, s => P a s
  | .draw _ k, s => ∀ b, Abides M P (k b) s
  | .ask (.inl x) k, s => ∀ r, M.hashes x r → Abides M P (k r) s
  | .ask (.inr x) k, s => M.allows s x ∧ ∀ r s', M.next s x r s' → Abides M P (k r) s'

namespace Abides
variable {M : Monitor p}
theorem mono {P P' : α → M.σ → Prop} (hP : ∀ a s, P a s → P' a s) {c : Code p α} {s} (h : Abides M P c s) : Abides M P' c s := by
  induction c generalizing s with
  | ret a => exact hP _ _ h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r e => ih r (h r e)
    | inr x => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e)⟩
theorem bind_iff {P : β → M.σ → Prop} (c : Code p α) (f : α → Code p β) (s) :
    Abides M P (c.bind f) s ↔ Abides M (fun a s => Abides M P (f a) s) c s := by
  induction c generalizing s with
  | ret a => rfl
  | draw q k ih => exact forall_congr' fun b => ih b s
  | ask x k ih => cases x with
    | inl x => exact forall₂_congr fun r _ => ih r s
    | inr x => exact and_congr_right' (forall₃_congr fun r s' _ => ih r s')
theorem seq_iff {P : β → M.σ → Prop} (c : Code p α) (f : α → Code p β) (s) :
    Abides M P (c >>= f) s ↔ Abides M (fun a s => Abides M P (f a) s) c s := bind_iff c f s
theorem map_iff {P : β → M.σ → Prop} (c : Code p α) (f : α → β) (s) : Abides M P (f <$> c) s ↔ Abides M (fun a s => P (f a) s) c s := bind_iff c _ s
theorem pure_iff {P : α → M.σ → Prop} (a : α) (s) : Abides M P (pure a) s ↔ P a s := Iff.rfl
theorem hash_iff {P : Out → M.σ → Prop} (x : Bytes) (s) : Abides M P (hash x) s ↔ ∀ r, M.hashes x r → P r s := Iff.rfl
theorem vault_iff {x : Ask p} {P : x.Reply → M.σ → Prop} (s) : Abides M P (vault x) s ↔ M.allows s x ∧ ∀ r s', M.next s x r s' → P r s' := Iff.rfl
theorem ite_iff {P : α → M.σ → Prop} (c : Prop) [Decidable c] (a b : Code p α) (s) :
    Abides M P (if c then a else b) s ↔ (c → Abides M P a s) ∧ (¬ c → Abides M P b s) := by split_ifs with h <;> simp [h]
theorem elim_iff {P : α → M.σ → Prop} (o : Option β) (a : Code p α) (f : β → Code p α) (s) :
    Abides M P (o.elim a f) s ↔ (o = none → Abides M P a s) ∧ ∀ b, o = some b → Abides M P (f b) s := by cases o <;> simp
theorem serve {Q σ : Type} {R : Q → Type} (I : σ → M.σ → Prop) (h : (x : Q) → σ → Code p (R x × σ))
    (step : ∀ x t s, I t s → Abides M (fun o s => I o.2 s) (h x t) s) (A : Prog Q R α) (t : σ) (s) (i : I t s) :
    Abides M (fun o s => I o.2 s) (A.serve h t) s := by
  induction A generalizing t s with
  | ret a => exact i
  | draw q k ih => exact fun b => ih b t s i
  | ask x k ih => exact (bind_iff _ _ _).2 ((step x t s i).mono fun o s i => ih o.1 o.2 s i)
theorem mapM (f : α → Code p β) (I : List α → List β → M.σ → Prop)
    (step : ∀ a l d s, I (a :: l) d s → Abides M (fun b s => I l (d ++ [b]) s) (f a) s) (l d s) (h : I l d s) :
    Abides M (fun bs s => I [] (d ++ bs) s) (l.mapM f) s := by
  induction l generalizing d s with
  | nil => simpa [pure_iff] using h
  | cons a l ih =>
    rw [List.mapM_cons, seq_iff]
    refine (step a l d s h).mono fun b s h => ?_
    rw [seq_iff]
    exact (ih _ s h).mono fun bs s h => by simpa [pure_iff] using h
theorem each {n : ℕ} (f : Fin n → Code p β) (P : Fin n → β → Prop) {s} (h : ∀ i, Abides M (fun b s' => s' = s ∧ P i b) (f i) s) :
    Abides M (fun v s' => s' = s ∧ ∀ i, P i (v i)) (Common.each n f) s := by
  induction n with
  | zero => exact ⟨rfl, fun i => i.elim0⟩
  | succ n ih =>
    rw [Common.each, seq_iff]
    refine (h 0).mono fun b s' ⟨e, hb⟩ => ?_
    rw [e, seq_iff]
    exact (ih (fun i => f i.succ) (fun i => P i.succ) fun i => h i.succ).mono fun v s' ⟨e, hv⟩ => ⟨e, Fin.cases hb hv⟩
end Abides

theorem fit_first {o : Fin 16 → Out} {c} (h : firstAdmitted (fun j => sampleInBall (o j)) = some c) : Fit c := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  exact ⟨by simpa using List.find?_some h, sampleInBall_abs _, sampleInBall_sum _⟩
theorem length_chals {picks : List (Option Chal)} (h : none ∉ picks) : (picks.filterMap id).map some = picks := by
  induction picks with
  | nil => rfl
  | cons a l ih =>
    cases a with
    | none => simp at h
    | some a => simpa using ih (by simpa using h)

variable {C : Finset p.Party} {Q : ℕ} {k : Public}
/-- What a link between the book and the record of a monitor must keep, act by act. The value Picks l κ i c s says what Pick gave. -/
structure Follows (M : Monitor p) (C : Finset p.Party) (Q : ℕ) (k : Public) (L : Book p → M.σ → Prop)
    (Picks : Listing p → p.Toss → ℕ → Option Chal → M.σ → Prop) : Prop where
  fades : ∀ {B B' s}, L B s → B'.records = B.records → B'.made = B.made → B'.committed = B.committed → B'.tries = B.tries → B'.key = B.key → L B' s
  nonce : ∀ {B s a}, L B s → .attempt a ∉ B.made → Abides M (fun _ s => L { B with made := insert (.attempt a) B.made } s) (vault (.nonce a)) s
  kit : ∀ {B s κ}, L B s → .kit κ ∉ B.made → Abides M (fun _ s => L { B with made := insert (.kit κ) B.made } s) (vault (.kit κ)) s
  coin : ∀ {B s n}, L B s → .coin n ∉ B.made → Abides M (fun _ s => L { B with made := insert (.coin n) B.made } s) (vault (.coin n)) s
  commit : ∀ {B s a split}, L B s → .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q → split.Sums C a →
    Abides M (fun _ s => L { B with committed := insert a B.committed, tries := B.tries + 1 } s) (vault (.commit a C split)) s
  plus : ∀ {B s κ l i}, L B s → Abides M (fun _ s => L B s) (vault (.plus κ l i)) s
  complete : ∀ {B s j l}, Sound C B → L B s → Lists B j l → (listed B j l).Agreed C (baseOf l) → Abides M
    (fun κ s => L (B.note l.coin { list := l, toss := κ }) s) (vault (.complete l)) s
  pick : ∀ {B s l κ i}, L B s → Abides M (fun c s' => L B s' ∧ Picks l κ i c s' ∧ ∀ i c, Picks l κ i c s → Picks l κ i c s') (pick k l κ i) s
  numbers : ∀ {B s n r t} {chals : List Chal}, Sound C B → L B s → B.records n = some r → r.numbers = [] → chals.length = r.list.positions.length →
    (∀ x ∈ r.list.positions, x.attempt ∈ B.committed ∧ .kit x.kit ∈ B.made) → (∀ i c, chals[i]? = some c → Picks r.list t i (some c) s) →
    Abides M (fun D s => L (B.note n { r with numbers := chals.zip D, true := t = r.toss }) s ∧ D.length = chals.length)
      ((r.list.positions.zip chals).mapM fun x => vault (.number x.1.attempt x.1.kit x.2)) s
  ready : ∀ {B s n r} u, L B s → B.records n = some r → L (B.note n { r with ready := u }) s
  ask : ∀ {B s n r x y}, Sound C B → L B s → B.records n = some r → r.list.positions[r.asked]? = some x → r.numbers[r.asked]? = some y →
    r.asked < r.ready → r.passed = none → Abides M (fun z s => L (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) s)
      (vault (.verdict x.attempt x.kit y.1 y.2)) s

/-- One act keeps the rules, the invariant and the link. -/
theorem Follows.act {M : Monitor p} {L Picks} (F : Follows M C Q k L Picks) (ok : p.Ok) (hf : #C ≤ p.f) {B : Book p} {s}
    (h : Sound C B) (hl : L B s) (x : Call p) : Abides M (fun o s => Sound C o.2 ∧ L o.2 s) (B.act C Q k x) s := by
  have same : Sound C B ∧ L B s := ⟨h, hl⟩
  have fade {B B' s} (h : Sound C B) (hl : L B s) (f : Fades C B B') (a : B'.made = B.made) (b : B'.committed = B.committed) (c : B'.tries = B.tries)
      (d : B'.key = B.key) : Sound C B' ∧ L B' s := ⟨h.fades f, F.fades hl f.records a b c d⟩
  have grow {B' : Book p} a b c d e f : Sound C B' := h.fades (.grow h.toLocal a b c d e f)
  cases x with
  | key => exact same
  | nonce a =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.nonce hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | kit κ =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.kit hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | coin n =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.coin hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | commit a split =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun e => (F.commit hl e.1 e.2.1 e.2.2 (split.fixed_sums ok hf a)).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (fun _ e => e) (Set.subset_insert ..), a⟩,
      fun _ => same⟩
  | plus κ l i => simp only [Book.act, Abides.map_iff]; exact (F.plus hl).mono fun _ _ a => ⟨h, a⟩
  | hold j y =>
    simp only [Book.act, Abides.pure_iff]
    by_cases e : j ∉ C ∧ y ∈ B.made ∧ B.mark j y = none
    · rw [if_pos e]
      exact fade h hl (Fades.one h.toLocal B.took ⟨e.1, e.2.1⟩ (by simp [e.2.2]) (by simp [e.2.2]) (by rintro a rfl; simp)) rfl rfl rfl rfl
    · rw [if_neg e]; exact same
  | take j a w =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs with e
    · exact fade h hl (Fades.one h.toLocal _ (h.honest j _ (by simp [e.1])) (by simp [e.1]) (by simp [e.1]) (by rintro a ⟨⟩ _; exact e.2)) rfl rfl rfl rfl
    · exact same
  | list j l =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    refine ⟨fun e => ?_, fun _ => same⟩
    have t : Lists B j l := ⟨⟨e.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1⟩, e.2.1, e.2.2.2.2.2.1⟩
    exact ⟨fun a => (F.complete h hl t a).mono fun κ _ b => ⟨h.completed ok hf t a κ _, F.fades b rfl rfl rfl rfl rfl⟩,
      fun a => ⟨h.list t a, F.fades hl rfl rfl rfl rfl rfl⟩⟩
  | number j n toss =>
    simp only [Book.act, Abides.elim_iff, Abides.ite_iff, Abides.seq_iff, Abides.pure_iff]
    refine ⟨fun _ => same, fun o ho => ⟨fun e => ?_, fun _ => same⟩⟩
    have := Abides.mapM (M := M) (LargeTables.pick k o.view.list toss) (fun l d s => L B s ∧ d.length + l.length = o.view.list.positions.length ∧
      l = List.range' d.length l.length ∧ ∀ i c, d[i]? = some c → Picks o.view.list toss i c s)
      (fun a l d s ⟨a₁, a₂, a₃, a₄⟩ => (F.pick a₁).mono fun c s' ⟨b₁, b₂, b₃⟩ => by
        rw [List.length_cons, List.range'_succ, List.cons.injEq] at a₃
        refine ⟨b₁, by simp at a₂ ⊢; omega, by simpa [add_assoc] using a₃.2, fun i c' e => ?_⟩
        rcases lt_or_ge i d.length with lt | ge
        · rw [List.getElem?_append_left lt] at e; exact b₃ _ _ (a₄ i c' e)
        · rw [List.getElem?_append_right ge, List.getElem?_singleton] at e
          split_ifs at e with z
          obtain rfl := Option.some.inj e
          rw [show i = d.length by omega, ← a₃.1]; exact b₂) (List.range o.view.list.positions.length) [] s
      ⟨hl, by simp, by simp [List.range_eq_range'], by simp⟩
    refine this.mono fun picks s ⟨hl, len, _, pk⟩ => ⟨fun _ => fade h hl (.close h.toLocal ..) rfl rfl rfl rfl, fun hn => ?_⟩
    have ch := length_chals hn
    have hc : (picks.filterMap id).length = o.view.list.positions.length := by simpa [← len] using congrArg List.length ch
    have h' := h.later ho (h.toss_later (t := toss) ho e hc)
    have hl' : L (B.send j n ⟨tossed o.view.list toss, picks.filterMap id⟩) s := F.fades hl rfl rfl rfl rfl rfl
    refine ⟨fun _ => ⟨h', hl'⟩, fun r hr => ⟨fun a => ?_, fun _ => ⟨h', hl'⟩⟩⟩
    obtain ⟨rl, rm⟩ := h.aligned ho e hc hr a
    obtain ⟨oc, -, -, -, -, om⟩ := h.opened j n o ho
    obtain ⟨-, -, ov, -, -, cm, -⟩ := h.called j _ oc
    have := F.numbers (t := toss) h' hl' hr rm (rl ▸ hc) (fun x hx => ⟨cm x (rl ▸ hx), by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      exact (h.honest j _ (by simp [om _ (mem_all.2 (.inr ⟨i, rl ▸ MoulinTables.Listing.at_kit hi⟩))])).2⟩)
      fun i c z => rl ▸ pk i _ (by rw [List.nil_append, ← ch, List.getElem?_map, z]; rfl)
    rw [show o.view.list.positions = r.list.positions by rw [rl]]
    refine this.mono fun D s z => ⟨h.numbers ho e hc hr a fun w => ov.2.1 ?_, z.1⟩
    have := congrArg List.length w
    rw [List.length_zip, z.2, min_self, hc] at this
    exact List.length_eq_zero_iff.1 this
  | release j n numbers count =>
    simp only [Book.act, Abides.pure_iff]
    cases e : B.next j n numbers count with
    | none => exact same
    | some o' =>
      obtain ⟨o, t, ho, -, a⟩ := next_later h.toLocal e
      have h₁ : Sound C (B.send j n o') ∧ L (B.send j n o') s := ⟨h.later ho a, F.fades hl rfl rfl rfl rfl rfl⟩
      generalize hB : B.send j n o' = B₁ at h₁
      have h₂ : ∀ B₂, B₂ = ((B₁.records n).elim B₁ fun r => if B₁.Agreed C o'.view ∧ r.true ∧ o'.view.numbers = r.numbers.map (·.2) then
          B₁.note n { r with ready := o'.view.sent } else B₁) → Sound C B₂ ∧ L B₂ s := by
        rintro _ rfl
        cases hr : B₁.records n with
        | none => exact h₁
        | some r =>
          simp only [Option.elim]
          split_ifs with z
          exacts [⟨h₁.1.ready hr z.2.1 _, F.ready _ h₁.2 hr⟩, h₁]
      simp only [Option.elim, hB]
      have h₃ := h₂ _ rfl
      split_ifs
      exacts [h₃, fade h₃.1 h₃.2 (.close h₃.1.toLocal ..) rfl rfl rfl rfl]
  | ask n =>
    simp only [Book.act, Abides.elim_iff, Abides.pure_iff]
    refine ⟨fun _ => same, fun r hr => ?_⟩
    split
    · next x y hx hy =>
      simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
      exact ⟨fun e => (F.ask h hl hr hx hy e.1 e.2).mono fun z _ a => ⟨h.ask hr e.2 z, a⟩, fun _ => same⟩
    · exact same
  | reclaim j n i =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs with e
    · obtain ⟨o, ho, -, r, r₁, r₂, r₃⟩ := e
      exact fade h hl (.reclaim h.toLocal ho r₁ r₂ r₃) rfl rfl rfl rfl
    · exact same
  | close j n => exact fade h hl (.close h.toLocal ..) rfl rfl rfl rfl
  | spend j y =>
    simp only [Book.act, Abides.pure_iff]
    split
    · exact fade h hl (.close h.toLocal ..) rfl rfl rfl rfl
    · next m a e =>
      exact fade h hl (Fades.one h.toLocal B.took (h.honest j _ (by simp [e])) (fun n z => a n (Option.some.inj (e.symm.trans z)))
        (fun _ => rfl) (by simp)) rfl rfl rfl rfl
    · exact same
  | restart j => exact fade h hl (.restart h.toLocal j) rfl rfl rfl rfl

/-- The monitor with no rule. -/
abbrev noRule (p : Profile) : Monitor p := ⟨Unit, fun _ _ => True, fun _ _ => True, fun _ _ _ _ => True⟩
theorem Abides.any {α : Type} (c : Code p α) (s : Unit) : Abides (noRule p) (fun _ _ => True) c s := by
  induction c with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => cases x with
    | inl x => exact fun r _ => ih r
    | inr x => exact ⟨trivial, fun r _ _ => ih r⟩
theorem Abides.leaves {α : Type} {P : α → Prop} {c : Code p α} (h : Abides (noRule p) (fun a _ => P a) c ()) : Leaves P c := by
  induction c with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun r => ih r (h r trivial)
    | inr x => exact fun r => ih r (h.2 r () trivial)
theorem follows_any : Follows (noRule p) C Q k (fun _ _ => True) fun _ _ _ _ _ => True where
  fades _ _ _ _ _ _ := trivial
  nonce _ _ := Abides.any ..
  kit _ _ := Abides.any ..
  coin _ _ := Abides.any ..
  commit _ _ _ _ _ := Abides.any ..
  plus _ := Abides.any ..
  complete _ _ _ _ := Abides.any ..
  pick _ := (Abides.any ..).mono fun _ _ _ => ⟨trivial, trivial, fun _ _ _ => trivial⟩
  numbers {B s n r t chals} _ _ _ _ hc _ _ := (Abides.mapM (M := noRule p) _ (fun l d _ => d.length + l.length = chals.length)
    (fun a l d s e => (Abides.any ..).mono fun _ _ _ => by simp at e ⊢; omega) _ [] s (by simp [hc])).mono fun D _ e => ⟨trivial, by simpa using e⟩
  ready _ _ _ := trivial
  ask _ _ _ _ _ _ _ := Abides.any ..
/-- **One step keeps the invariant,** whatever the hash and the vault answer. -/
theorem Sound.step (ok : p.Ok) (hf : #C ≤ p.f) {B : Book p} (h : Sound C B) (x : Call p) : Leaves (fun o => Sound C o.2) (Book.step C Q x B) := by
  unfold Book.step
  split
  · exact Abides.leaves ((follows_any.act ok hf h trivial x (s := ())).mono fun _ _ e => e.1)
  · split
    · refine Abides.leaves ?_
      simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
      exact ⟨fun _ => h, fun _ => ⟨trivial, fun _ _ _ => h.fades (.grow h.toLocal rfl rfl rfl rfl (fun _ e => e) fun _ e => e)⟩⟩
    · exact h

end LargeTables.Signer.Using
