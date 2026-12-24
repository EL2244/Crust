import Sylvanite.Proof.Math.Passwords.YardStoryKit
/-! The story through the machine ends well whenever `Harden.story` does. -/
namespace Sylvanite.Pw.Yard
open Final Harden Web Account Limit Lock
variable {K St SK α β : Type} {shape : Bytes → Option Shape} {w : Web K} {a pw : Bytes}

theorem Twin.and {R : α → β → Prop} {P : α → Prop} {c : Party K St SK α} {c' : Party K St SK β} (h : Twin R c c') (p : Post P c) :
    Twin (fun a b => R a b ∧ P a) c c' := ⟨by
  have {x : Hon K St SK (Except Err α)} {y} (h : Mim (Rel R) x y) {x'} (p : Mim (Rel fun a b => a = b ∧ P a) x x') :
      Mim (Rel fun a b => R a b ∧ P a) x y := by
    induction h generalizing x' with
    | @pure a b h =>
      cases p with
      | @pure _ d p => rcases a with _ | a <;> rcases b with _ | b <;> rcases d with _ | d <;>
          first | exact .pure h | exact h.elim | exact p.elim | exact .pure ⟨h, p.2⟩
    | query q _ ih => cases p with | query _ p => exact .query q fun r => ih r (p r)
    | sample q _ ih => cases p with | sample _ p => exact .sample q fun r => ih r (p r)
  exact this h.out p.out⟩

theorem start_post (x r n) : Post (fun o => o.2.account = a ∧ o.2.record = r ∧ o.2.x = x) (start shape w a x r n : Party K St SK _) :=
  .skip fun _ => .skip fun _ => .skip fun _ => .skip fun _ => .pure ⟨rfl, rfl, rfl, rfl⟩

def Sets (a k : Bytes) (keep : Option Bytes) (o : Bytes × Waiting St × Bytes) : Prop :=
  o.2.1.account = a ∧ o.2.1.record.kref = k ∧ ∀ z ∈ keep, o.2.2 = z

theorem enrol_post (keep) : Post (Sets a w.key.1 keep) (enrol shape w a pw keep : Party K St SK _) :=
  Twin.step (P := fun y => ∀ z ∈ keep, y = z) (by
      cases keep; exacts [(Twin.any _).mono fun _ _ e => ⟨e.1, nofun⟩, .pure ⟨rfl, fun _ e => Option.some.inj e⟩])
    fun _ e => .skip fun _ => .skip fun _ => .skip fun _ => (start_post ..).step fun _ g => .pure ⟨rfl, g.1, g.2.1 ▸ rfl, e⟩
theorem rekey_post (o) : Post (Sets o.account w.key.1 (some o.secret)) (rekey shape w o : Party K St SK _) :=
  .skip fun _ => .skip fun _ => (start_post ..).step fun _ g => .pure ⟨rfl, g.1, g.2.1 ▸ rfl, fun _ e => Option.some.inj e⟩
theorem verify_says (e) : Post (fun o => o.2.1.account = a ∧ ∀ x, Record.read.all e = .ok x →
    o.2.2 = decide (x.kref ≠ w.key.1 ∨ x.stretch ≠ w.stretch)) (verify shape w a pw (some e) : Party K St SK _) :=
  .skip fun _ => (Twin.lift _).step fun _ g => .skip fun _ => (start_post ..).step fun _ g' =>
    .pure ⟨rfl, g'.1, fun _ h => by cases g.symm.trans h; rfl⟩

/-- If the bytes are read as a record, its key is `k`. -/
def Names (k e : Bytes) : Prop := ∀ x, Record.read.all e = .ok x → x.kref = k

theorem enrolled_post (p : Waiting St) (x resp) : Post (Names p.record.kref) (enrolled p x resp : Party K St SK _) := by
  refine .skip fun _ => .skip fun v => (Twin.lift _).mono fun e _ g => ⟨g.1, fun x h => ?_⟩
  replace g := g.2
  unfold Record.bytes at g
  cases c : put8 p.record.kref with
  | error _ => rw [c] at g; cases g
  | ok y =>
    rw [c] at g; cases g
    simp only [Parser.all_eq_ok, Record.read, Parser.bind_eq_ok] at h
    obtain ⟨n, z, e₁, e₂⟩ := h
    have e₀ : num 1 (1 :: y ++ p.record.handle ++ p.record.stretch.bytes ++ v) =
      .ok (1, y ++ (p.record.handle ++ p.record.stretch.bytes ++ v)) := by simp only [List.append_assoc]; rfl
    cases e₀.symm.trans e₁
    rw [if_neg (by simp), Parser.bind_of_ok (field8_eq_ok.2 ⟨y, c, rfl⟩)] at e₂
    simp only [Parser.bind_eq_ok, Parser.pure_apply, Except.ok.injEq, Prod.mk.injEq] at e₂
    obtain ⟨_, _, -, _, _, -, _, _, -, rfl, -⟩ := e₂
    rfl

theorem verified_twin (p : Waiting St) (st st' resp) : Twin (fun o o' => o.secret = o'.secret ∧ o.account = p.account ∧
    o'.account = p.account ∧ o.handle = o'.handle ∧ o.stale = (if st then some p.x else none) ∧ o'.stale = if st' then some p.x else none)
    (verified p st resp : Party K St SK _) (verified p st' resp) :=
  .skip fun _ => .skip fun _ => .pure ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem answers_brief (seen tag) (l : List (SK × Bytes × Bytes × ℕ)) (h : ∀ x ∈ l, x.2.2.2 < 2 ^ 20) :
    Post (fun o => ∀ r ∈ o.1, r.length ≤ 2 ^ 20 * l.length) (answers seen tag l : Party K St SK _) := by
  induction l with
  | nil => exact .pure ⟨rfl, by rintro _ ⟨⟩; rfl⟩
  | cons x l ih =>
    obtain ⟨sk, req, id, len⟩ := x
    have ih := ih fun x c => h x (.tail _ c)
    have hl : len < 2 ^ 20 := h _ (.head _)
    have app {r : Bytes} (e : r.length = len) (o : Option Bytes) (y : ∀ r ∈ o, r.length ≤ 2 ^ 20 * l.length) :
        ∀ x ∈ o.map (r ++ ·), x.length ≤ 2 ^ 20 * (l.length + 1) := by
      intro x c
      obtain ⟨v, a, rfl⟩ := Option.map_eq_some_iff.1 c
      have := y v a
      rw [List.length_append]; omega
    unfold answers
    split
    · rename_i c
      exact ih.map (by rintro o _ ⟨rfl, y⟩; exact ⟨rfl, app (of_decide_eq_true (Option.filter_eq_some_iff.1 c).2) o.1 y⟩)
    refine .skip ?_
    rintro (_ | r)
    · exact .pure ⟨rfl, nofun⟩
    dsimp only
    split
    · exact .pure ⟨rfl, nofun⟩
    · rename_i c; exact ih.map (by rintro o _ ⟨rfl, y⟩; exact ⟨rfl, app (not_not.1 c) o.1 y⟩)

theorem serve_short (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20) (keys seen rates tenant m now full q) :
    Post (fun o => ∀ r ∈ o.1, r.length < 2 ^ 23) (serve shape keys seen rates tenant m now full q : Party K St SK _) := by
  refine (Twin.lift _).step fun o e => .skip fun _ => ?_
  have two := Carry.few_two m o e
  unfold evaluate
  refine (Twin.mapM (P := fun x => x.2.2.2 < 2 ^ 20) _ fun a => .skip fun _ => (Twin.need ..).step fun s c =>
    .skip fun _ => .skip fun _ => .pure ⟨rfl, hs _ s c⟩).step fun l y => ?_
  have k {o' : Option Bytes × List (Bytes × Bytes)} (v : ∀ r ∈ o'.1, r.length ≤ 2 ^ 20 * l.length) : ∀ r ∈ o'.1, r.length < 2 ^ 23 :=
    fun r c => by
      have := v r c
      have : l.length ≤ 2 := (y.1.trans (List.length_map _)).trans_le two
      omega
  dsimp only
  split_ifs
  · refine .skip fun _ => (answers_brief _ _ l y.2).step fun o v => ?_
    split_ifs
    exacts [.pure ⟨rfl, k v⟩, .skip fun _ => .pure ⟨rfl, k v⟩]
  · refine (answers_brief _ _ l y.2).step fun o v => ?_
    split_ifs
    exacts [.pure ⟨rfl, k v⟩, .skip fun _ => .pure ⟨rfl, k v⟩]

variable {r : Rate} {rates : Rate × Rate} {tenant : Bytes} {keys : List (Key SK)} {q : Quota} {t : ℕ × ℕ} {s : Home}
  {u σ a₀ a₁ b₀ b₁ : ℕ} (hs : ∀ k, ∀ s ∈ shape k, s.resp < 2 ^ 20)
  (A : Window rates a₀ a₁) (B : Window (r, r) b₀ b₁) (h₁ : t.1 ≤ a₁) (h₂ : t.2 ≤ b₁) (hσ : σ ≤ t.1)
  (hq : Spare rates q 2 t.1) (f : Holds r s.ledger 1 t.2)

include hs A h₁ hσ hq in
theorem answer_twin {n m} (hn : n ≤ 2) (h : Carry.Few n m) (sp : Spare rates s.quota (n + u) σ) :
    Twin (fun o b => o.1 = b ∧ b.length < 2 ^ 23 ∧ ∃ q', o.2 = { s with quota := q' } ∧ Spare rates q' u t.1)
      (answer shape rates tenant keys t m s)
      (Harden.answer shape rates tenant keys ⟨fun _ => none, t.1, false, q⟩ m : Party K St SK _) := by
  have z : Twin (fun o o' => o.1 = o'.1 ∧ Spare rates o.2.2 u t.1)
      (serve shape keys (fun _ => none) rates tenant m t.1 false s.quota : Party K St SK _)
      (serve shape keys (fun _ => none) rates tenant m t.1 false q) :=
    (Twin.lift _).step fun x hx => .skip fun _ => evaluate_twin (fun _ _ k => spend_twin A h₁ (sp.later A le_rfl hσ h₁)
      (hq.later A hn le_rfl h₁) (by simpa using k.trans (by simpa using h x hx))) (sp.later A (by omega) hσ h₁)
  refine (Twin.and z (serve_short hs ..)).bind fun o o' y => ?_
  have l := y.2
  rw [← y.1.1]
  cases e : o.1 with
  | none => exact .throw _
  | some b => exact .pure ⟨rfl, l b e, _, rfl, y.1.2⟩

theorem visit_bind {first : Act K St SK (Next St)} {c : Party K St SK α} {m : α → Bytes} {j : α → Account.Job St} {k : Next St × Home → Party K St SK Prop}
    (e : act r t.2 first s = (fun o => (.send (m o) (j o), s)) <$> c) :
    visit shape r rates tenant keys t first s >>= k = c >>= fun o => answer shape rates tenant keys t (m o) s >>= fun y =>
      act r t.2 (resume (.ok y.1) (j o)) y.2 >>= k := by
  show (act r t.2 first s >>= _) >>= k = _
  rw [e, bind_map_left, bind_assoc]
  exact bind_congr fun o => bind_assoc ..

include hs A B h₁ h₂ hσ hq f

theorem set_top {first : Act K St SK (Next St)} {c : Party K St SK _} {old κ keep k k'} (p : Post (Sets a κ keep) c)
    (e : act r t.2 first s = (fun o => (.send o.1 (.set o.2.1 o.2.2 old), s)) <$> c) (h : s.records a = old)
    (sp : Spare rates s.quota (2 + u) σ)
    (g : ∀ e x q', Spare rates q' u t.1 → Names κ e → (∀ z ∈ keep, x = z) →
      Top (k (.done x, ⟨max s.ledger t.2, Function.update s.records a (some e), q'⟩)) (k' (e, x))) :
    Top (visit shape r rates tenant keys t first s >>= k)
      (setUp shape rates tenant keys ⟨fun _ => none, t.1, false, q⟩ c >>= k') := by
  rw [visit_bind e, setUp, bind_assoc]
  refine .step p fun o y => ?_
  simp only [bind_assoc, pure_bind]
  refine .twin (answer_twin hs A h₁ hσ hq le_rfl (Carry.few_two _) sp) ?_
  rintro ⟨b, _⟩ _ ⟨rfl, l, q', rfl, sp'⟩
  rw [set_eq (s := { s with quota := q' }) B h₂ f l (y.1 ▸ h), bind_map_left]
  exact .step (enrolled_post ..) fun e n => y.1 ▸ g e _ q' sp' (y.2.1 ▸ n) y.2.2

theorem test_top {new : Option Bytes} {e κ} {k : Next St × Home → Party K St SK Prop} {k'} (ha : a.length < 2 ^ 20) (hp : pw.length < 2 ^ 20)
    (hn : ∀ y ∈ new, List.length y < 2 ^ 20) (h : s.records a = some e) (n : Names κ e)
    (hk : ((w.key :: w.older).lookup κ).isSome) (sp : Spare rates s.quota (1 + u) σ)
    (g : ∀ (o : Opened) x (m : Record) q', Spare rates q' u t.1 → o.account = a → Record.read.all e = .ok m →
      ∀ st : Bool, st = decide (m.kref ≠ w.key.1 ∨ m.stretch ≠ w.stretch) → o.stale = (if st then some x else none) →
      Top (k ((new.or (if st then some pw else none)).elim (.done o.secret) fun z => .passed
        ⟨a, z, if new.isNone then some o.handle else none, if new.isNone then some x else none, o.secret, e⟩,
        ⟨max s.ledger t.2, s.records, q'⟩)) (k' o)) :
    Top (visit shape r rates tenant keys t (begin shape w (new.elim (.check a pw) (.change a pw))) s >>= k)
      (Harden.test shape rates tenant a keys w ⟨fun _ => none, t.1, false, q⟩ pw e >>= k') := by
  cases hm : Record.read.all e with
  | error x =>
    refine .lost ?_
    simp only [Harden.test, verify, bind_assoc, Option.elim, hm]
    exact .bind fun _ => .throw
  | ok m =>
  rw [visit_bind (test_eq B h₂ f ha hp hn h hm (n m hm ▸ hk)), Harden.test, bind_assoc]
  refine .step ((Twin.and (verify_says e) (Carry.verify_post pw e)).mono (R' := fun x y => x = y ∧ (x.2.1.account = a ∧
    x.2.2 = decide (m.kref ≠ w.key.1 ∨ m.stretch ≠ w.stretch)) ∧ Carry.Few 1 x.1)
    fun _ _ y => ⟨y.1.1, ⟨y.1.2.1, y.1.2.2 m hm⟩, y.2.1⟩) fun o y => ?_
  simp only [bind_assoc]
  refine .twin (answer_twin hs A h₁ hσ hq (by omega) y.2 sp) ?_
  rintro ⟨b, _⟩ _ ⟨rfl, l, q', rfl, sp'⟩
  rw [check_eq (s := { s with quota := q' }) B h₂ f l (y.1.1 ▸ h), bind_map_left]
  refine .twin (verified_twin ..) ?_
  rintro o₁ o₂ ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩
  have := g o₂ o.2.1.x m q' sp' (e₃.trans y.1.1) hm _ y.1.2 e₆
  rwa [e₁, e₂, e₄, e₅, y.1.1]

omit A B h₁ h₂ hσ hq f

omit hs in
theorem top_bind {c : Tale K St SK α} {g : α → Tale K St SK Prop} {y} (h : Top (c s >>= fun o => (g o.1).run' o.2) y) :
    Top ((c >>= g).run' s) y := by
  have : (c >>= g).run' s = c s >>= fun o => (g o.1).run' o.2 := map_bind ..
  rwa [this]

theorem story_top {t : ℕ → ℕ × ℕ} (h : Start r rates t 6 (fun _ => s.ledger) s.quota 10) (h₀ : s.records a = none)
    {pw'} (ha : a.length < 2 ^ 20) (hp : pw.length < 2 ^ 20) (hp' : List.length pw' < 2 ^ 20) (decoy) (old new : Login.Both K SK) :
    Top (story shape r rates tenant t a decoy pw pw' old new s)
      (Harden.story shape rates tenant a (fun i => ⟨fun _ => none, (t (min i 6)).1, false, s.quota⟩) decoy pw pw' old new :
        Party K St SK _) := by
  have x i (hi : i ≤ 6 := by omega) := (h.mono hi).1
  have y i (hi : i ≤ 6 := by omega) := (h.mono hi).2
  have m i := h.mono (Nat.le_succ i)
  have z i (hi : i ≤ 6 := by omega) := h.spare.later h.server (m := 2) (by omega) (h.mono (Nat.zero_le i)).1 (x i hi)
  have f i : Holds r s.ledger 1 (t i).2 := h.fits i
  have m₀ := (m 0).2; have m₁ := (m 1).2; have m₂ := (m 2).2; have m₃ := (m 3).2; have m₄ := (m 4).2; have m₅ := (m 5).2
  have f₁ := f 1; have f₂ := f 2; have f₃ := f 3; have f₄ := f 4; have f₅ := f 5; have f₆ := f 6
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd] at m₀ m₁ m₂ m₃ m₄ m₅
  have g {v i} (e : v ≤ max s.ledger (t i).2) (f : Holds r s.ledger 1 (t i).2) : Holds r v 1 (t i).2 := by
    unfold Holds at *; omega
  have own (k : Key K) (l) : ((k :: l).lookup k.1).isSome := by obtain ⟨_, _⟩ := k; simp [List.lookup]
  have two : (((new.kref, new.pk) :: [(old.kref, old.pk)]).lookup old.kref).isSome := by
    simp only [List.lookup]; split <;> simp
  unfold story Harden.story
  refine top_bind (set_top (u := 8) hs h.server h.client (x 0) (y 0) le_rfl (z 0) (f 0) (enrol_post none)
    (enrol_eq h.client (y 0) (f 0) ha hp h₀) h₀ h.spare fun e k q₀ s₀ n₀ _ => ?_)
  refine top_bind (test_top (u := 7) (new := none) hs h.server h.client (x 1) (y 1) (m 0).1 (z 1) (g (by dsimp only; omega) f₁) ha hp nofun
    (Function.update_self ..) n₀ (own ..) s₀ fun o₁ _ r₁ q₁ s₁ _ _ st₁ _ c₁ => ?_)
  cases st₁
  swap
  · exact .lost (.bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure fun c => by simp [c₁] at c)
  refine top_bind (test_top (u := 6) (new := none) hs h.server h.client (x 2) (y 2) (m 1).1 (z 2) (g (by dsimp only; omega) f₂) ha hp nofun
    (Function.update_self ..) n₀ two s₁ fun o₂ x₂ r₂ q₂ s₂ a₂ _ st₂ _ c₂ => ?_)
  cases st₂
  · refine .lost ?_
    simp only [setUp, rekey, bind_assoc, c₂]
    exact .bind fun _ => .throw
  obtain ⟨k₂, _, h₂, _⟩ := o₂
  cases a₂; cases c₂
  refine top_bind (set_top (u := 4) hs h.server h.client (x 3) (y 3) (m 2).1 (z 3) (g (by dsimp only; omega) f₃) (rekey_post _)
    (renew_eq h.client (y 3) (g (by dsimp only; omega) f₃) _) (Function.update_self ..) s₂ fun e' k₃ q₃ s₃ n₃ c₃ => ?_)
  refine top_bind (top_bind (test_top (u := 3) (new := some pw') hs h.server h.client (x 4) (y 4) (m 3).1 (z 4) (g (by dsimp only; omega) f₄) ha hp
    (by rintro _ ⟨⟩; exact hp') (Function.update_self ..) n₃ (own ..) s₃ fun o₄ x₄ r₄ q₄ s₄ _ e₄ st₄ d₄ c₄ => ?_))
  refine top_bind (set_top (u := 1) hs h.server h.client (x 5) (y 5) (m 4).1 (z 5) (g (by dsimp only; omega) f₅) (enrol_post _)
    (renew_eq h.client (y 5) (g (by dsimp only; omega) f₅) _) (Function.update_self ..) s₄ fun e'' k₅ q₅ s₅ n₅ c₅ => ?_)
  refine top_bind (test_top (u := 0) (new := none) hs h.server h.client (x 6) (y 6) (m 5).1 (z 6) (g (by dsimp only; omega) f₆) ha hp' nofun
    (Function.update_self ..) n₅ (own ..) s₅ fun o₆ _ r₆ q₆ s₆ _ _ st₆ _ c₆ => ?_)
  cases st₆
  swap
  · exact .lost (.pure fun c => by simp [c₆] at c)
  refine .pure fun c => ⟨?_, rfl, rfl, ⟨r₄, by simp [e₄, Except.toOption], ?_⟩, by dsimp only; omega, fun b n => by simp [n]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at c ⊢
    exact ⟨c.1.1, c.1.2.1, (c₃ _ rfl).trans c.1.2.1, c.1.2.2.1, (c₅ _ rfl).trans c.1.2.2.1, c.1.2.2.2⟩
  · have := c.2 o₄ (by simp)
    rw [c₄, d₄] at this
    simpa using this

end Sylvanite.Pw.Yard
