import MoulinTables.Proof.Use.Records
import Common.Laws
import Common.Tools.Challenge

/-! # Code that keeps the rules of a monitor, and one act of the book -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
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

variable {C C' : Finset p.Party} {Q : ℕ} {k : Public}
open Book in
/-- What a link between the book and the record of a monitor must keep, act by act. The value `Picks l κ i c s` says what Pick gave. -/
structure Follows (M : Monitor p) (C C' : Finset p.Party) (Q : ℕ) (k : Public) (L : Book p → M.σ → Prop)
    (Picks : Listing p → Toss → ℕ → Option Chal → M.σ → Prop) : Prop where
  fades : ∀ {B B' s}, B.Sound C C' → Fades C C' B B' → B'.made = B.made → B'.committed = B.committed → B'.tries = B.tries → B'.key = B.key →
    L B s → L B' s
  nonce : ∀ {B s a known}, B.Sound C C' → L B s → .attempt a ∉ B.made →
    Abides M (fun _ s => L { B with made := insert (.attempt a) B.made } s) (vault (.nonce a known)) s
  kit : ∀ {B s κ known}, B.Sound C C' → L B s → .kit κ ∉ B.made →
    Abides M (fun _ s => L { B with made := insert (.kit κ) B.made } s) (vault (.kit κ known)) s
  coin : ∀ {B s n}, B.Sound C C' → L B s → .coin n ∉ B.made → Abides M (fun _ s => L { B with made := insert (.coin n) B.made } s) (vault (.coin n)) s
  commit : ∀ {B s a split}, B.Sound C C' → L B s → .attempt a ∈ B.made → a ∉ B.committed → B.tries < Q → split.Sums C a →
    Abides M (fun _ s => L { B with committed := insert a B.committed, tries := B.tries + 1 } s) (vault (.commit a C split)) s
  plus : ∀ {B s κ l i}, L B s → Abides M (fun _ s => L B s) (vault (.plus κ l i)) s
  list : ∀ {B s j l}, B.Sound C C' → L B s → B.Lists j l → L (B.listed j l) s
  complete : ∀ {B s j l}, B.Sound C C' → L B s → B.Lists j l → (B.listed j l).Agreed C l.base → Abides M
    (fun κ s => L { (B.listed j l).note l.coin { list := l, toss := κ } with signed := l.msg :: B.signed } s) (vault (.complete l)) s
  pick : ∀ {B s l κ i}, L B s → Abides M (fun c s' => L B s' ∧ Picks l κ i c s' ∧ ∀ i c, Picks l κ i c s → Picks l κ i c s') (pick k l κ i) s
  step : ∀ {B s j n o toss reply more chals}, B.Sound C C' → L B s → B.lists j n = some o → L (B.stepped j n o toss reply more chals) s
  masks : ∀ {B s j n o toss reply more chals r}, B.Sound C C' → L B s → B.lists j n = some o →
    o.chals.length + more ≤ o.view.list.positions.length → chals.length = more → B.records n = some r →
    (B.stepped j n o toss reply more chals).Agreed C (next o toss reply more) →
    (∀ i c, chals[i]? = some c → Picks o.view.list (next o toss reply more).toss (o.chals.length + i) (some c) s) → ∀ (T : Prop) [Decidable T],
    (T → r.true ∧ (next o toss reply more).toss = r.toss) → Abides M (fun D s => L ((B.stepped j n o toss reply more chals).note n
      { r with masks := r.masks ++ chals.zip D, true := T, ready := if T then o.chals.length else r.ready }) s ∧ D.length = more)
      (((new o more).zip chals).mapM fun x => vault (.mask x.1.attempt x.1.kit x.2)) s
  ask : ∀ {B s n r x y}, B.Sound C C' → L B s → B.records n = some r → r.list.positions[r.asked]? = some x → r.masks[r.asked]? = some y →
    r.asked < r.ready → r.passed = none → Abides M (fun z s => L (B.note n { r with asked := r.asked + 1, passed := z.map fun _ => r.asked }) s)
      (vault (.verdict x.attempt x.kit y.1 y.2)) s

open Book in
/-- One act keeps the rules, the invariant and the link. -/
theorem Follows.act {M : Monitor p} {L Picks} (F : Follows M C C' Q k L Picks) (ok : p.Ok) (hC : C ⊆ C') (hf : #C' ≤ p.f) {B : Book p} {s}
    (h : B.Sound C C') (hl : L B s) (x : Call p) : Abides M (fun o s => o.2.Sound C C' ∧ L o.2 s) (B.act C C' Q k x) s := by
  have same : B.Sound C C' ∧ L B s := ⟨h, hl⟩
  have fade {B' s} (hl : L B s) (f : Fades C C' B B') (a : B'.made = B.made) (b : B'.committed = B.committed) (c : B'.tries = B.tries)
      (d : B'.key = B.key) : B'.Sound C C' ∧ L B' s := ⟨h.fades f, F.fades h f a b c d hl⟩
  have grow {B' : Book p} a b c d e f : B'.Sound C C' := h.fades (.grow h.toLocal a b c d e f)
  cases x with
  | key => exact same
  | nonce a known =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.nonce h hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | kit κ known =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.kit h hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | coin n =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun _ => same, fun e => (F.coin h hl e).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (Set.subset_insert ..) fun _ e => e, a⟩⟩
  | commit a split =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    exact ⟨fun e => (F.commit h hl e.1 e.2.1 e.2.2.1 e.2.2.2).mono fun _ _ a => ⟨grow rfl rfl rfl rfl (fun _ e => e) (Set.subset_insert ..), a⟩,
      fun _ => same⟩
  | plus κ l i => simp only [Book.act, Abides.map_iff]; exact (F.plus hl).mono fun _ _ a => ⟨h, a⟩
  | hold j y =>
    simp only [Book.act, Abides.pure_iff]
    by_cases e : j ∈ p.preparers \ C ∧ y ∈ B.made ∧ B.mark j y = none
    · rw [if_pos e]
      exact fade hl (Fades.one h.toLocal B.took ⟨(mem_sdiff.1 e.1).2, e.2.1⟩ (by simp [In, e.2.2]) (by simp [e.2.2]) (by rintro a rfl; simp)) rfl rfl rfl rfl
    · rw [if_neg e]; exact same
  | take j a w =>
    simp only [Book.act, Abides.pure_iff]
    split_ifs with e
    · exact fade hl (Fades.one h.toLocal _ (h.honest j _ (by simp [e.1])) (by simp [In, e.1]) (by simp [e.1]) (by rintro a ⟨⟩ _; exact e.2)) rfl rfl rfl rfl
    · exact same
  | list j l =>
    simp only [Book.act, Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
    refine ⟨fun e => ?_, fun _ => same⟩
    have t : B.Lists j l := ⟨⟨e.1, e.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1⟩, e.2.2.1, e.2.2.2.2.2.2.1, e.2.2.2.2.2.2.2.1⟩
    exact ⟨fun a => (F.complete h hl t a).mono fun κ _ b => ⟨h.completed ok hC hf t a κ _, b⟩, fun a => ⟨h.list t a, F.list h hl t⟩⟩
  | step j n toss reply more =>
    simp only [Book.act, Abides.elim_iff, Abides.ite_iff, Abides.seq_iff, Abides.pure_iff]
    refine ⟨fun _ => same, fun o ho => ⟨fun e => ?_, fun _ => same⟩⟩
    have := Abides.mapM (M := M) (MoulinTables.pick k o.view.list (next o toss reply more).toss) (fun l d s => L B s ∧ d.length + l.length = more ∧
      l = List.range' (o.chals.length + d.length) l.length ∧ ∀ i c, d[i]? = some c → Picks o.view.list (next o toss reply more).toss (o.chals.length + i) c s)
      (fun a l d s ⟨a₁, a₂, a₃, a₄⟩ => (F.pick a₁).mono fun c s' ⟨b₁, b₂, b₃⟩ => by
        rw [List.length_cons, List.range'_succ, List.cons.injEq] at a₃
        refine ⟨b₁, by simp at a₂ ⊢; omega, by simpa [add_assoc] using a₃.2, fun i c' e => ?_⟩
        rcases lt_or_ge i d.length with lt | ge
        · rw [List.getElem?_append_left lt] at e; exact b₃ _ _ (a₄ i c' e)
        · rw [List.getElem?_append_right ge, List.getElem?_singleton] at e
          split_ifs at e with z
          obtain rfl := Option.some.inj e
          rw [show i = d.length by omega, ← a₃.1]; exact b₂) (List.range' o.chals.length more) [] s ⟨hl, by simp, by simp, by simp⟩
    refine this.mono fun picks s ⟨hl, len, _, pk⟩ => ⟨fun _ => fade hl (.close h.toLocal ..) rfl rfl rfl rfl, fun hn => ?_⟩
    have ch := length_chals hn
    have hc : (picks.filterMap id).length = more := by simpa [← len] using congrArg List.length ch
    refine ⟨fun a => ⟨h.step ho e.2.1 hc (.inr a), F.step h hl ho⟩, fun r hr => ⟨fun a => ?_, fun a => ⟨h.step ho e.2.1 hc (.inl a), F.step h hl ho⟩⟩⟩
    refine (F.masks h hl ho e.2.1 hc hr a (fun i c z => pk i _ (by rw [List.nil_append, ← ch, List.getElem?_map, z]; rfl))
      (r.true ∧ (next o toss reply more).toss = r.toss ∧ reply = (r.masks.drop o.sent).map (·.2)) fun z => ⟨z.1, z.2.1⟩).mono fun D s z => ⟨?_, z.1⟩
    exact h.masks ho e.2.1 hc hr a (by rw [List.length_zip, hc, z.2, min_self]) _
  | ask n =>
    simp only [Book.act, Abides.elim_iff, Abides.pure_iff]
    refine ⟨fun _ => same, fun r hr => ?_⟩
    split
    · next x y hx hy =>
      simp only [Abides.ite_iff, Abides.map_iff, Abides.pure_iff]
      exact ⟨fun e => (F.ask h hl hr hx hy e.1 e.2).mono fun z _ a => ⟨h.ask hr e.1 e.2 z, a⟩, fun _ => same⟩
    · exact same
  | reclaim j n i =>
    simp only [Book.act, Abides.pure_iff]
    split
    · next o ho =>
      split_ifs with e
      · exact fade hl (.reclaim h.toLocal ho e.2) rfl rfl rfl rfl
      · exact same
    · exact same
  | close j n => exact fade hl (.close h.toLocal ..) rfl rfl rfl rfl
  | spend j y =>
    simp only [Book.act, Abides.pure_iff]
    split
    · exact fade hl (.close h.toLocal ..) rfl rfl rfl rfl
    · exact fade hl (.close h.toLocal ..) rfl rfl rfl rfl
    · next m a b e =>
      exact fade hl (Fades.one h.toLocal B.took (h.honest j _ (by simp [e])) (fun n z => z.elim (fun z => a n (Option.some.inj (e.symm.trans z)))
        fun z => b n (Option.some.inj (e.symm.trans z))) (fun _ => rfl) (by simp)) rfl rfl rfl rfl
    · exact same
  | restart j => exact fade hl (.restart h.toLocal j) rfl rfl rfl rfl

end MoulinTables
