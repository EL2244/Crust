import Rime.Mldsa87.Proof.BoxBook
import Rime.Mldsa87.Proof.BoxPlan
import Rime.Proof.Box.Renyi
noncomputable section
namespace Rime.Mldsa87.Box.Law
open Classical Finset Function Shared.Games Common
open Rime.Core (Lands)
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn] (C' : PieceSet (Gs ρ W)) (O : Opener ρ Cn)
abbrev St (ρ : Row) (W : World ρ.n) := Front ρ W (Staged ρ W)
def Full (s : St ρ W) : Content ρ W → Prop
  | .inl p => ∃ a, s.book.slots p.1 = some a ∧ (a.full s.x.img p.1).isSome | .inr _ => False
def plans (s : St ρ W) : Finset (Fin W.qC × Dig) := univ.filter fun p => (s.x.plan p).isSome
def lone (s : St ρ W) : Finset (Fin W.qC) := univ.filter fun n => ∃ c f, s.book.said n = some (c, f) ∧ ¬ Full s c
def total (cw cf cp : ℝ) (s : St ρ W) : ℝ := ρ.K * (s.book.next * cw + #(plans s) * cp + #(lone s) * cf)
structure Inv (s : St ρ W) : Prop where
  book : s.book.Ok
  good : ¬ s.lost → Both ρ s.k.A
  checked : ∀ i E, s.shares i = some E → ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf E i S)
  loaded : ∀ n x, s.book.toks n = some x → ∀ j ∉ W.C, (s.shares j).isSome
  plain : ∀ n i S, s.book.toks n = some (i, S) → ¬ Leads i S → ∃ R w, s.x.img n = .plain R w
  next : s.book.next ≤ W.qC
  plan : ∀ p, (s.x.plan p).isSome → .inl p ∈ s.book.contents ∧ Full s (.inl p)
variable {s : St ρ W} {n tk : Fin W.qC} {mu : Dig} {i : Fin ρ.n} {a : Slot ρ W} {cw cf cp : ℝ}
theorem Inv.share (H : Inv s) {x j} {S : SignerSet (Gs ρ W)} (hx : s.book.toks n = some x) (hj : j ∈ honest S) :
    keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (s.share j S) := by
  obtain ⟨E, e⟩ := Option.isSome_iff_exists.1 (H.loaded n x hx j (mem_sdiff.1 hj).2)
  rw [Front.share, e]; exact H.checked j E e S (mem_sdiff.1 hj).1
theorem total_cap (H : Inv s) (h₀ : 0 ≤ cw) (h₁ : 0 ≤ cf) (h₂ : ρ.honest #W.C * cf ≤ cp) :
    total cw cf cp s ≤ ρ.K * (W.qC * cw + W.qS * cp) := by
  have p0 : 0 ≤ cp := (mul_nonneg (Nat.cast_nonneg _) h₁).trans h₂
  have a₁ : #(plans s) ≤ #(s.book.contents.filter (Full s)) :=
    card_le_card_of_injOn Sum.inl (fun p hp => mem_filter.2 (H.plan p (mem_filter.1 hp).2)) Sum.inl_injective.injOn
  have a₂ : #(lone s) ≤ #(s.book.contents.filter (¬ Full s ·)) * ρ.honest #W.C := by
    refine (card_le_card (t := (s.book.contents.filter (¬ Full s ·)).biUnion s.book.answers) fun n hn => ?_).trans
      (card_biUnion_le_card_mul _ _ _ fun c _ => H.book.answers_le c)
    obtain ⟨c, f, e, k⟩ := (mem_filter.1 hn).2
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨Book.mem_contents.2 ⟨n, f, e⟩, k⟩, mem_filter.2 ⟨mem_univ _, f, e⟩⟩
  have a₃ := (card_filter_add_card_filter_not (s := s.book.contents) (Full s)).le.trans H.book.few
  have b₁ : (#(plans s) : ℝ) ≤ #(s.book.contents.filter (Full s)) := by exact_mod_cast a₁
  have b₂ : (#(lone s) : ℝ) ≤ #(s.book.contents.filter (¬ Full s ·)) * ρ.honest #W.C := by exact_mod_cast a₂
  have b₃ : (#(s.book.contents.filter (Full s)) : ℝ) + #(s.book.contents.filter (¬ Full s ·)) ≤ W.qS := by exact_mod_cast a₃
  have b₄ : (s.book.next : ℝ) ≤ W.qC := by exact_mod_cast H.next
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have c₂ : (#(lone s) : ℝ) * cf ≤ #(s.book.contents.filter (¬ Full s ·)) * cp :=
    (mul_le_mul_of_nonneg_right b₂ h₁).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  nlinarith [mul_le_mul_of_nonneg_right b₁ p0, mul_le_mul_of_nonneg_right b₃ p0, mul_le_mul_of_nonneg_right b₄ h₀]
theorem total_rise {s' : St ρ W} (h₀ : 0 ≤ cw) (h₁ : 0 ≤ cf) (h₂ : 0 ≤ cp) (x y z : ℕ) (a : s.book.next + x ≤ s'.book.next)
    (b : #(plans s) + y ≤ #(plans s')) (c : #(lone s) + z ≤ #(lone s')) :
    total cw cf cp s - total cw cf cp s' ≤ -(ρ.K * (x * cw + y * cp + z * cf)) := by
  have a' : (s.book.next : ℝ) + x ≤ s'.book.next := by exact_mod_cast a
  have b' : (#(plans s) : ℝ) + y ≤ #(plans s') := by exact_mod_cast b
  have c' : (#(lone s) : ℝ) + z ≤ #(lone s') := by exact_mod_cast c
  have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_right a' h₀)
    (mul_le_mul_of_nonneg_right b' h₂)) (mul_le_mul_of_nonneg_right c' h₁)) (Nat.cast_nonneg (α := ℝ) ρ.K)
  unfold total; linarith

theorem fresh_some {S} (h : s.fresh i S = some n) :
    s.book.fresh = some n ∧ ¬ s.lost ∧ i ∈ honest S ∧ ∀ j ∉ W.C, (s.shares j).isSome := by
  simpa only [Front.fresh, Option.filter_eq_some_iff, decide_eq_true_eq] using h
def made (s : St ρ W) (n : Fin W.qC) (x : Option (Fin ρ.n × SignerSet (Gs ρ W))) (l : Bool) (y : Img ρ) : St ρ W :=
  { s with book := s.book.made n x, lost := l, x := { s.x with img := update s.x.img n y } }
theorem full_made (H : Inv s) (h : s.book.fresh = some n) {x l y} (c) : Full (made s n x l y) c ↔ Full s c := by
  rcases c with p | _
  · refine exists_congr fun a => and_congr_right fun e => ?_
    obtain ⟨j, ht, -⟩ := H.book.slot p.1 a e
    have : p.1 ≠ n := fun k => by rw [k, H.book.fresh_none h] at ht; cases ht
    simp only [made, Slot.full, update_of_ne this]
  · rfl
theorem Inv.made (H : Inv s) {S} (h : s.fresh i S = some n) {x l y} (hx : x = none ∨ x = some (i, S))
    (hy : ¬ Leads i S → x = none ∨ ∃ R w, y = .plain R w) : Inv (Law.made s n x l y) := by
  obtain ⟨hf, hl, hi, hs⟩ := fresh_some h
  refine ⟨H.book.made hf fun y e => ?_, fun _ => H.good hl, H.checked, fun _ _ _ => hs, fun m j T e k => ?_, ?_,
    fun p e => ⟨(H.plan p e).1, (full_made H hf _).2 (H.plan p e).2⟩⟩
  · rcases hx with rfl | rfl <;> cases e; exact hi
  · by_cases u : m = n
    · subst u; simp only [Law.made, Book.made, update_self] at e ⊢
      rcases hx with rfl | rfl <;> cases e
      exact (hy k).resolve_left nofun
    · simp only [Law.made, Book.made, update_of_ne u] at e ⊢; exact H.plain m j T e k
  · exact Nat.succ_le_of_lt (Book.fresh_val hf ▸ n.2)
theorem lone_made (H : Inv s) (h : s.book.fresh = some n) {x l y} : lone (made s n x l y) = lone s :=
  filter_congr fun _ _ => exists₂_congr fun c _ => and_congr_right fun _ => not_congr (full_made H h c)
theorem full_activate (H : Inv s) {total lists c} (hc : c ∈ s.book.contents) : Full (s.activate tk total lists).2 c ↔ Full s c := by
  cases h : (s.book.activate tk total lists).1
  · simp only [Front.activate, Book.activate_false h]
  obtain ⟨i, S, -, -, hs, e⟩ := Book.activate_true h
  rcases c with p | _
  · obtain ⟨m, f, u⟩ := Book.mem_contents.1 hc
    obtain ⟨a, _, v, -⟩ := H.book.onto m p.1 p.2 f u
    have : p.1 ≠ tk := fun k => by rw [k, hs] at v; cases v
    simp only [Front.activate, e, Full, update_of_ne this]
  · rfl
theorem activate_same (b : Book ρ W) (tk total lists) : let b' := (b.activate tk total lists).2
    b'.toks = b.toks ∧ b'.said = b.said ∧ b'.next = b.next := by
  cases h : (b.activate tk total lists).1
  · simp only [Book.activate_false h, and_self]
  · obtain ⟨_, _, -, -, -, e⟩ := Book.activate_true h; simp only [e, and_self]
theorem Inv.activate (H : Inv s) (tk total lists) : Inv (s.activate tk total lists).2 := by
  obtain ⟨e₁, e₂, e₃⟩ := activate_same s.book tk total lists
  refine ⟨H.book.activate .., H.good, H.checked, fun n x e => H.loaded n x (e₁ ▸ e), fun n i S e => H.plain n i S (e₁ ▸ e),
    e₃.trans_le H.next, fun p e => ⟨?_, (full_activate H (H.plan p e).1).2 (H.plan p e).2⟩⟩
  obtain ⟨m, f, u⟩ := Book.mem_contents.1 (H.plan p e).1
  exact Book.mem_contents.2 ⟨m, f, (congrFun e₂ m).trans u⟩
theorem lone_activate (H : Inv s) (tk total lists) : lone (s.activate tk total lists).2 = lone s := by
  have e := (activate_same s.book tk total lists).2.1
  refine filter_congr fun m _ => exists₂_congr fun c f => ?_
  rw [show (s.activate tk total lists).2.book.said m = s.book.said m from congrFun e m]
  exact and_congr_right fun u => not_congr (full_activate H (Book.mem_contents.2 ⟨m, f, u⟩))

def noted (s : St ρ W) (b : Book ρ W) (p : Fin W.qC × Dig → Option (Plan ρ)) : St ρ W := { s with book := b, x := { s.x with plan := p } }
theorem Inv.noted (H : Inv s) {b : Book ρ W} (ok : b.Ok) (e₁ : b.toks = s.book.toks) (e₂ : b.slots = s.book.slots)
    (e₃ : b.next = s.book.next) (e₄ : s.book.contents ⊆ b.contents) {p}
    (hp : ∀ q, (p q).isSome → (s.x.plan q).isSome ∨ .inl q ∈ b.contents ∧ Full s (.inl q)) : Inv (Law.noted s b p) := by
  refine ⟨ok, H.good, H.checked, fun n x e => H.loaded n x (e₁ ▸ e), fun n i S e => H.plain n i S (e₁ ▸ e), e₃.trans_le H.next,
    fun q e => ?_⟩
  have := (hp q e).elim (fun u => ⟨e₄ (H.plan q u).1, (H.plan q u).2⟩) id
  exact ⟨this.1, by simpa only [Law.noted, Full, e₂] using this.2⟩
theorem lone_note (H : Inv s) (hn : n ∉ s.book.asked) {c f} {b : Book ρ W} (e₁ : b.said = (s.book.note n c f).said)
    (e₂ : b.slots = s.book.slots) (p) : lone s ⊆ lone (noted s b p) ∧ (¬ Full s c → #(lone s) + 1 ≤ #(lone (noted s b p))) := by
  have z := H.book.said_none hn
  have full (d) : Full (noted s b p) d ↔ Full s d := by rcases d with _ | _ <;> simp only [noted, Full, e₂]
  have sub : lone s ⊆ lone (noted s b p) := fun m hm => by
    obtain ⟨d, g, u, v⟩ := (mem_filter.1 hm).2
    refine mem_filter.2 ⟨mem_univ _, d, g, ?_, (full d).not.2 v⟩
    exact (congrFun e₁ m).trans ((update_of_ne (fun k => by rw [k, z] at u; cases u) ..).trans u)
  refine ⟨sub, fun k => card_lt_card ⟨sub, fun h => ?_⟩⟩
  obtain ⟨_, _, u, -⟩ := (mem_filter.1 (h (mem_filter.2 ⟨mem_univ n, c, f, (congrFun e₁ n).trans (update_self ..), (full c).not.2 k⟩))).2
  rw [z] at u; cases u
theorem lands_each {Z β : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {P : β → Prop} :
    ∀ {m : ℕ} {f : Fin m → Prog Z V β}, (∀ k, Lands ν P (f k)) → Lands ν (fun v => ∀ k, P (v k)) (each m f)
  | 0, _, _ => Lands.all _ fun _ k => k.elim0
  | _ + 1, _, h => (h 0).bind fun _ u => (lands_each fun k => h k.succ).bind fun _ v => Lands.pure (Fin.cases u v)
theorem challenge_admissible {filt o c} (h : challenge filt o = some c) : admissible filt c := by
  unfold challenge at h; generalize sampleInBall o = z at h; split_ifs at h with k; cases h; exact k
theorem lands_picked (A total tk mu u) :
    Lands Deep.law (fun p => ∀ k y, p.2 k = some y → admissible ρ.filt y.c) (picked (W := W) A total tk mu u) := by
  refine (Lands.all (P := fun _ => True) _ fun _ => trivial).bind fun o _ => (lands_each (P := fun r : Option Pick =>
    ∀ y, r = some y → admissible ρ.filt y.c) fun k => ?_).bind fun v h => Lands.pure h
  refine (Lands.all (P := fun _ => True) _ fun _ => trivial).bind fun ct _ =>
    (Lands.all (P := fun _ => True) _ fun _ => trivial).bind fun o _ => Lands.pure fun y e => ?_
  obtain ⟨c, h, rfl⟩ := Option.map_eq_some_iff.1 e
  exact challenge_admissible h
theorem may_some (h : (s.book.may n tk mu).filter (fun _ => ¬ s.lost) = some (i, a)) : s.book.may n tk mu = some (i, a) ∧ ¬ s.lost := by
  simpa only [Option.filter_eq_some_iff, decide_eq_true_eq] using h
theorem Inv.stop (H : Inv s) {x} (h : s.book.toks n = some x) : Inv { s with book := s.book.stop n } :=
  H.noted (p := s.x.plan) (H.book.stop (by rw [h]; rfl)) rfl rfl rfl (subset_refl _) fun _ => .inl
omit [Fintype Cn] [Nonempty Cn] in
theorem Inv.reply (H : Inv s) (h : s.book.may n tk mu = some (i, a)) (l u x p) :
    ∀ r ∈ (Box.reply O l s n tk mu i a u x p).support, Inv r.2 := fun r hr => by
  obtain ⟨-, hs, -, hn, -⟩ := Book.may_iff.1 h
  have sub (f) : (s.book.note n (.inl (tk, mu)) f).contents = insert _ s.book.contents := Book.contents_note (H.book.said_none hn)
  unfold Box.reply at hr; split_ifs at hr with k <;> obtain ⟨q, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  · refine H.noted (H.book.give h _ _) rfl rfl rfl ((subset_insert ..).trans (sub _).ge) fun y e => ?_
    by_cases u : y = (tk, mu)
    · subst u; exact .inr ⟨(sub _).ge (mem_insert_self ..), a, hs, k⟩
    · exact .inl (by simpa only [update_of_ne u] using e)
  · exact H.noted (p := s.x.plan) (H.book.note_on h _) rfl rfl rfl ((subset_insert ..).trans (sub _).ge) fun _ => .inl
theorem Inv.common (H : Inv s) (x : Call ρ W) : Lands Deep.law (fun r => Inv r.2 ∧ total cw cf cp r.2 = total cw cf cp s)
    (Box.common C' x s) := by
  cases x with
  | tries => exact Lands.pure ⟨⟨H.book, H.good, H.checked, H.loaded, H.plain, H.next, H.plan⟩, rfl⟩
  | deal img =>
    refine Lands.pure ?_; unfold Front.deal; split_ifs
    exacts [⟨⟨H.book, H.good, H.checked, H.loaded, H.plain, H.next, H.plan⟩, rfl⟩, ⟨H, rfl⟩]
  | load i E =>
    have share {E : Pieces ρ W} (h : ∀ S : SignerSet (Gs ρ W), i ∈ S.1 → keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt (shareOf E i S)) :
        Inv { s with shares := update s.shares i (some E) } := by
      refine ⟨H.book, H.good, fun j E' e S hS => ?_, fun n x e j hj => ?_, H.plain, H.next, H.plan⟩ <;> by_cases e' : j = i
      · subst e'; simp only [update_self, Option.some.injEq] at e; subst e; exact h S hS
      · exact H.checked j E' (by simpa [e'] using e) S hS
      · simp [e']
      · simpa [e'] using H.loaded n x e j hj
    have lose : Inv { s with lost := true } := ⟨H.book, fun h => (h rfl).elim, H.checked, H.loaded, H.plain, H.next, H.plan⟩
    refine Lands.pure ?_; unfold Front.load; split
    · dsimp only; split_ifs with h₁ h₂ h₃ h₄
      exacts [⟨share h₃.2, rfl⟩, ⟨lose, rfl⟩, ⟨share h₄.2, rfl⟩, ⟨lose, rfl⟩, ⟨H, rfl⟩]
    · exact ⟨H, rfl⟩
  | activate tk t lists =>
    refine Lands.pure ⟨H.activate .., ?_⟩
    unfold total; rw [lone_activate H, show (s.activate tk t lists).2.book.next = _ from (activate_same s.book tk t lists).2.2]; rfl
  | commit | ask | askOff => exact Lands.pure ⟨H, rfl⟩
  | _ => exact Lands.map (Lands.all _ fun _ => ⟨H, rfl⟩)
theorem keeps (l : Box.Law) (x : Call ρ W) (H : Inv s) : Lands Deep.law (fun r => Inv r.2) (staging C' O l x s) := by
  have all {β : Type} (p : D ρ W β) := Lands.all (ν := Deep.law) (P := fun _ => True) p fun _ => trivial
  cases x with
  | commit i S =>
    rcases h : s.fresh i S with _ | n <;> simp only [staging, h]
    · exact Lands.pure H
    refine (all _).bind fun b _ => ?_
    split_ifs
    · exact Lands.pure (by simpa only [made, update_eq_self] using H.made h (l := s.lost) (y := s.x.img n) (.inl rfl) fun _ => .inl rfl)
    · refine Lands.map (Lands.sample fun r hr => H.made h (.inr rfl) fun k => .inr ?_)
      simp only [makeLaw, if_neg k, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
      obtain ⟨R, -, w, -, rfl⟩ := hr; exact ⟨R, w, rfl⟩
  | ask n tk mu =>
    rcases h : (s.book.may n tk mu).filter (fun _ => ¬ s.lost) with _ | ⟨i, a⟩ <;> simp only [staging, h]
    · exact Lands.pure H
    refine (all _).bind fun u _ => ?_
    rcases u with _ | u
    · exact Lands.pure H
    refine (all _).bind fun b _ => ?_
    split_ifs
    · exact Lands.pure (H.stop (H.book.may_seat (may_some h).1).1)
    · exact (all _).bind fun p _ => Lands.sample (H.reply O (may_some h).1 l u _ _)
  | askOff n ct c =>
    rcases h : (s.book.mayOff n ct).filter (fun _ => ¬ s.lost) with _ | ⟨i, S⟩ <;> simp only [staging, h]
    · exact Lands.pure H
    have m := (Option.filter_eq_some_iff.1 h).1
    refine (all _).bind fun b _ => ?_
    split_ifs
    · exact Lands.pure (H.stop (Book.mayOff_iff.1 m).1)
    · exact Lands.map (Lands.all _ fun f => H.noted (p := s.x.plan) (H.book.note_off m f) rfl rfl rfl
        ((subset_insert ..).trans (Book.contents_note (H.book.said_none (Book.mayOff_iff.1 m).2.2.1)).ge) fun _ => .inl)
  | _ => exact (H.common (cw := 0) (cf := 0) (cp := 0) C' _).mono fun _ h => h.1
end Rime.Mldsa87.Box.Law
