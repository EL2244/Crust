import HelpersCores.Wire.Proof.Opens
import HelpersCores.Wire.Proof.Parts
/-! # Each move keeps the facts -/
noncomputable section
namespace HelpersCores.Wire
open Classical Finset Function Common Common.KeyOnly
open NunatakCores (Profile Parties Item Plan Vault Name Request View Chal)
open NunatakCores.Plain (Widths Ask Seen Safe Scene)
variable {p : Profile} {Γ : Parties} {L : Locks} {C : Cast p Γ L} {K : ℕ} {ω : Widths} {Q : ℕ} {g : Bytes → Out} {key : Key} {ε : ℝ}
  {B : Book p Γ} {D : Desk C} {u : Below p Γ L} {α : Name} {k : Fin K} {t : Lay C K} {ex : Name → Prop}

variable (ω Q g key k) in
structure Good (W : Book p Γ × Desk C) (u : Below p Γ L) (t : Lay C K) : Prop where
  (fine : Fine ω Q g key W.1 W.2 u fun _ => False) (laid : Laid ω key W.1 W.2 u k t) (rowed : Rowed W.1 W.2 k t)
theorem Fine.weaken {ex'} (i : Fine ω Q g key B D u ex) (h : ∀ a, ex a → ex' a) : Fine ω Q g key B D u ex' :=
  { i with split := fun a r z => i.split a r fun e => z (h a e), opened := fun a r y v z => i.opened a r y v fun e => z (h a e) }
theorem Fine.fixed' (i : Fine ω Q g key B D u ex) {a X} (h : (α.1, a) ∈ D.handed) (e : front B D α = some X) : Fixed B D α := by
  have : B.rounds α ≠ none := fun z => by
    rw [front, z] at e; revert e; cases B.requests[α.1]? <;> nofun
  obtain ⟨r, x, d, -⟩ := i.whole.base.sound.entered α (i.whole.base.sound.rounds α this)
  exact ⟨(i.handed _ a h).1, (i.handed _ a h).2.1, (i.handed _ a h).2.2, r, x, d⟩
theorem Fine.fixed (ok : C.Ok) (i : Fine ω Q g key B D u ex) {l X} (h : B.status l α.1 = .passed) (e : front B D α = some X) : Fixed B D α :=
  let ⟨r, _⟩ := i.whole.base.sound.joined l α.1 (by rw [h]; nofun); let ⟨a, ha⟩ := exists_honest ok r; i.fixed' (i.taken l _ h a ha) e
/-- The call reads no secret but the key. -/
def Keyed : Act C → Prop | .row _ | .send _ (.own ..) => False | _ => True
theorem run_secret {w pub} {z z' : Secrets p} (e : z.s = z'.s) {l : List (Act C)} (h : ∀ y ∈ l, Keyed y) : runAll w pub z B D k l = runAll w pub z' B D k l := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [runAll, runAll, ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    cases y with
    | row r => exact (h _ List.mem_cons_self).elim
    | part => rfl
    | send j y => rw [Act.run, Act.run, show sendIn w pub z B D j y = sendIn w pub z' B D j y from funext fun κ => by
        cases y <;> first | exact (h _ List.mem_cons_self).elim | simp only [sendIn, e]]
variable (ok : C.Ok) (okΓ : Γ.Ok) (okL : L.Ok ε)
include ok okΓ
theorem due_messages (i : Fine ω Q g key B D u ex) {n r y} (hr : B.At n r) (took : Took B n r y) :
    ∀ a ∈ messages key.pub B D n y, Due ω key B D u a ∧ Keyed a := by
  have use {m j} {f : Front C → Finset C.Helper → NunatakCores.Told → List (Act C)} {P : Act C → Prop}
      (h : ∀ X v, Fixed B D (n, m) → Facts B D u (n, m) X r → B.replies (n, m) j = some v → ∀ a ∈ f X (X.R \ C.bad) v, P a) :
      ∀ a ∈ (front B D (n, m)).elim [] fun X => (B.replies (n, m) j).elim [] (f X (X.R \ C.bad)), P a := by
    cases e : front B D (n, m) with
    | none => nofun
    | some X =>
      cases e' : B.replies (n, m) j with
      | none => nofun
      | some v =>
        have fx := i.fixed ok (i.whole.replied (by rw [e']; nofun)) e
        obtain ⟨X', r', f⟩ := i.facts ok okΓ fx
        cases f.unique e; cases hr.unique f.at
        exact h X v fx f e'
  cases y with
  | same x =>
    cases x with
    | top m j msg =>
      simp only [messages]
      cases e : front B D (n, m) with
      | none => nofun
      | some X =>
        simp only [Option.elim_some, List.mem_map, mem_toList]
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨⟨i.fixed ok (i.whole.base.sound.tops _ j (by rw [show B.tops (n, m) j = _ from took]; nofun)) e, X, e, rfl, ha, took⟩, trivial⟩
    | _ => nofun
  | bits m j b => exact use (f := fun X R v => [.send j (.low (n, m) X.crew key.pub.1.2 X.plan.nonce R v b)]) fun X v fx f e a ha => by cases List.mem_singleton.1 ha; exact ⟨⟨fx, X, f.front, rfl, rfl, rfl, rfl, e, f.plan ▸ took⟩, trivial⟩
  | third m j =>
    refine use (f := fun X R v => (List.finRange p.slots).map (fun b => .send j (.low (n, m) X.crew key.pub.1.2 X.plan.nonce R v b)) ++
      .send j (.resp (n, m) X.crew X.plan.nonce R v) :: R.toList.map fun a => .part (.sub (n, m) a j) j 0) fun X v fx f e a ha => ?_
    simp only [List.mem_append, List.mem_map, List.mem_cons, mem_toList] at ha
    rcases ha with ⟨b, -, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    exacts [⟨⟨fx, X, f.front, rfl, rfl, rfl, rfl, e, i.spent f.at took ⟨f.size, f.plan ▸ .inr ⟨b, rfl⟩⟩⟩, trivial⟩, ⟨⟨fx, X, f.front, rfl, rfl, rfl, e, took⟩, trivial⟩,
      ⟨⟨fx, X, f.front, ha, took⟩, trivial⟩]
  | fourth m j w =>
    simp only [messages]
    split_ifs with z
    · refine use (f := fun X _ v => (Γ.signers X.crew).toList.map fun o => .send j (.lock (n, m) X.crew (X.panel \ C.bad) v w o)) fun X v fx f e a ha => ?_
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
      exact ⟨⟨fx, X, f.front, rfl, rfl, mem_toList.1 ho, e, z⟩, trivial⟩
    · nofun
  | _ => nofun
theorem Good.later {B' D' u'} (h : Good ω Q g key k (B, D) u t) (i : Fine ω Q g key B' D' u' fun _ => False) (l : Later ω key B D u B' D' u')
    (e : D'.found = D.found) (e' : D'.handed = D.handed) : Good ω Q g key k (B', D') u' t :=
  ⟨i, h.laid.later ok okΓ h.fine l e, h.rowed.later ok okΓ h.fine l e'⟩
include okL
theorem Good.run {β : Type} (h : Good ω Q g key k (B, D) u t) {l : List (Act C)} (due : ∀ y ∈ l, Due ω key B D u y) (f : List C.U → β) :
    Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t') ((fun m => (f m, B, D)) <$> runAll ω key.pub (secrets ω key u) B D k l) u t :=
  .map ((walks_all ok okΓ okL h.fine h.laid due (.inr h.rowed)).mono (by rintro _ _ _ ⟨rfl, a, b, -⟩; exact ⟨⟨h.fine, a, b.rowed h.rowed⟩, b⟩))

theorem walks_call (h : Good ω Q g key k (B, D) u t) (x : Call p Γ L) :
    Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t') (step ω g Q key.pub (secrets ω key u) k (.call x) (B, D)) u t := by
  refine .ite (fun _ => ⟨h, .refl⟩) fun kept => ?_
  have other {x : Call p Γ L} (hx : ∀ n y, x ≠ .move n y) : Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t')
      ((fun r => ((some r.1, ([] : List C.U)), r.2, D)) <$> onBatch (Book.step ω g Q key.pub x B)) u t := by
    refine .map (.of_goes ((goes_stable (goes_and (h.fine.whole.step okΓ x) (grows_other (T := fun _ _ => False) (T' := fun _ => False) (T'' := fun _ => False)
      h.fine.closed hx)) h.fine.whole.base.wf h.fine.whole.base.exact.copies).mono ?_))
    rintro o c s V ⟨⟨w, gr⟩, st⟩
    obtain ⟨i, l⟩ := h.fine.step (u' := (c, s, V)) (ex' := fun _ => False) okΓ w gr st nofun (by simp) (fun _ => .inl rfl) nofun
    exact ⟨h.later ok okΓ i l rfl rfl, .refl⟩
  cases x with
  | propose | drop | restart | cover => exact other nofun
  | move n y =>
    have plain {y : HelpersCores.Move p Γ} (st : ∀ m, y ≠ .stored m) (gate : ∀ l, y = .take l → ∀ a ∉ C.bad, (n, a) ∈ D.handed) :
        Goes ω Q g key (fun o c s V => Fine ω Q g key o.2 D (c, s, V) (fun a => a.1 = n ∧ o.1 ≠ none ∧ ∃ j, y = .third a.2 j ∨ ∃ b, y = .bits a.2 j b) ∧
          Later ω key B D u o.2 D (c, s, V) ∧ (o.1 ≠ none → ∃ r, B.At n r ∧ Took o.2 n r y)) (Book.step ω g Q key.pub (.move n y) B) u.1 u.2.1 u.2.2 :=
      (goes_move okΓ h.fine n y).mono fun o c s V ⟨⟨w, gr, tk⟩, z⟩ =>
        let ⟨i, l⟩ := h.fine.step (u' := (c, s, V)) okΓ w gr z (fun l m e => e.1 ▸ gate l e.2) (fun a e => e.resolve_left id) (fun _ => .inl rfl)
          fun a e => absurd e.2.1 (st _)
        ⟨i, l, tk⟩
    refine .seq (.of_goes (Goes.mono (Φ := fun o c s V => Fine ω Q g key o.2 D (c, s, V) (fun a => a.1 = n ∧ o.1 ≠ none ∧ ∃ j, y = .third a.2 j ∨ ∃ b, y = .bits a.2 j b) ∧
      Later ω key B D u o.2 D (c, s, V) ∧ (o.1 ≠ none → ∃ r, B.At n r ∧ Took o.2 n r y)) ?_ ((Goes.ite_iff ..).2 ⟨fun gate => plain ?_ ?_, fun gate => ?_⟩)))
    rotate_left
    · rintro m rfl; exact kept trivial
    · rintro l rfl; exact gate
    · cases y with
      | take j => exact (plain (y := .same (.fail j)) nofun nofun).mono fun _ _ _ _ e => ⟨e.1.weaken (by simp), e.2.1, fun z => (e.2.2 z).imp fun _ x => ⟨x.1, trivial⟩⟩
      | _ => exact absurd trivial gate
    rintro ⟨o, B₁⟩ c s V ⟨i₁, l₁, tk⟩
    refine .ite (fun e => ⟨h.later ok okΓ (i₁.weaken fun a z => z.2.1 e) l₁ rfl rfl, .refl⟩) fun e => ?_
    obtain ⟨r, hr, tk⟩ := tk e
    refine .seq (.of_goes (Goes.mono (Φ := fun o c' s' V' => Fine ω Q g key o.1 o.2 (c', s', V') (fun _ => False) ∧ Later ω key B₁ D (c, s, V) o.1 o.2 (c', s', V') ∧
      o.2.found = D.found ∧ o.2.handed = D.handed) ?_ ?_))
    swap
    · cases y with
      | bits m j b | third m j => exact goes_opens okΓ (i₁.weaken (by rintro ⟨_, _⟩ ⟨rfl, -, _, z⟩; simp at z; simp [z]))
      | _ => exact ⟨i₁.weaken (by simp), ⟨{ closed := i₁.closed }, .refl, fun _ => rfl, fun _ _ => rfl⟩, rfl, rfl⟩
    rintro ⟨B₂, D₂⟩ c₂ s₂ V₂ ⟨i₂, l₂, e₁, e₂⟩
    have tk₂ : Took B₂ n r y := by
      cases y with
      | same x => cases x <;> first | exact l₂.grows.tops _ _ _ tk | trivial
      | bits => exact l₂.grows.spent _ _ _ tk
      | third => exact l₂.grows.third _ _ tk
      | _ => trivial
    have due := due_messages ok okΓ i₂ (l₂.grows.at _ _ (l₁.grows.at _ _ hr)) tk₂
    dsimp only at due ⊢
    rw [run_secret (z := secrets ω key u) (z' := secrets ω key (c₂, s₂, V₂)) rfl fun y hy => (due y hy).2]
    exact (h.later ok okΓ i₂ (l₁.trans l₂) e₁ e₂).run ok okΓ okL (fun y hy => (due y hy).1) _

theorem walks_hand (h : Good ω Q g key k (B, D) u t) (n a ν) :
    Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t') (step ω g Q key.pub (secrets ω key u) k (.hand n a ν) (B, D)) u t := by
  simp only [step]
  cases hr : B.requests[n]? with
  | none => exact ⟨h, .refl⟩
  | some r =>
    refine .ite (fun ⟨a1, a2, a3, a4⟩ => ?_) fun _ => ⟨h, .refl⟩
    let D₁ : Desk C := { D with batch := update D.batch n ((D.batch n).getD ν) }
    have batch (m) (e : D.batch m ≠ none) : D₁.batch m = D.batch m := by
      by_cases z : m = n
      · subst z; obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e; simp [D₁, e]
      · exact update_of_ne z ..
    have i₁ : Fine ω Q g key B D₁ u fun _ => False := { h.fine with handed := fun m b e => let ⟨x, y, z⟩ := h.fine.handed m b e; ⟨x, batch m y ▸ y, z⟩ }
    have h₁ := h.later ok okΓ i₁ ⟨{ closed := i₁.closed }, .refl, fun _ => rfl, batch⟩ rfl rfl
    have named : D₁.batch n ≠ none := by simp [D₁]
    have i₂ : Fine ω Q g key B { D₁ with handed := insert (n, a) D.handed } u fun _ => False := { i₁ with
      handed := by rintro m b (⟨⟨⟩⟩ | e); exacts [⟨a2, named, a4⟩, i₁.handed m b e]
      taken := fun l m e b hb => .inr (i₁.taken l m e b hb) }
    have l₂ := h₁.laid.later ok okΓ i₁ (D' := { D₁ with handed := insert (n, a) D.handed }) ⟨{ closed := i₁.closed }, .refl, fun _ => rfl, fun _ _ => rfl⟩ rfl
    have rows : ∀ y ∈ handOff B n r a, (∃ ρ, y = .row ρ) ∧ Due ω key B { D₁ with handed := insert (n, a) D.handed } u y := fun y hy => by
      obtain ⟨m, hm, hy⟩ := List.mem_flatMap.1 hy
      have fx : Fixed B { D₁ with handed := insert (n, a) D.handed } (n, m) := ⟨a2, named, a4, r, hr, List.mem_range.1 hm⟩
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hy
      rcases hy with (⟨z, rfl⟩ | ⟨-, rfl | rfl | rfl⟩) | ⟨-, o, -, rfl⟩
      · obtain ⟨r', x, -, -, made, -⟩ := i₁.whole.extra.passed n a2
        cases x.symm.trans hr
        exact ⟨⟨_, rfl⟩, named, (i₁.whole.base.linked.made _).1 (made _ ⟨m, .inl ⟨List.mem_range.1 hm, z.1, rfl⟩⟩), r, hr⟩
      all_goals exact ⟨⟨_, rfl⟩, fx⟩
    refine .map ((walks_all ok okΓ okL i₂ l₂ (fun y hy => (rows y hy).2) (.inl fun y hy => (rows y hy).1)).mono ?_)
    rintro _ _ t' ⟨rfl, x, b, z⟩
    refine ⟨⟨i₂, x, ?_⟩, b⟩
    rintro m a' r' (⟨⟨⟩⟩ | e) hr' ρ y
    · cases hr.symm.trans hr'; exact z ρ y
    · exact b.rowed h₁.rowed m a' r' e hr' ρ y

theorem walks_look (h : Good ω Q g key k (B, D) u t) (y : Target C) :
    Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t') (step ω g Q key.pub (secrets ω key u) k (.look y) (B, D)) u t := by
  refine .ite (fun _ => ⟨h, .refl⟩) fun found => ?_
  obtain ⟨r, v, hr, seed⟩ := h.laid.found y (not_not.1 found)
  replace seed := h.laid.seeds _ _ seed
  rw [show B.requests[y.name.1]? = some r from hr, Option.elim_some]
  have one {a : Act C} (e : Due ω key B D u a) := h.run ok okΓ okL (l := [a]) (by simpa using e) id
  cases y with
  | top α a =>
    obtain ⟨-, msg, all⟩ := seed
    have tops (l hl) := (h.laid.sent _ l (all l hl)).1
    obtain ⟨X, r', f⟩ := h.fine.facts ok okΓ (tops _ (okΓ.hidden _)).1
    cases hr.unique f.at
    have tp (l) (hl : l ∈ Γ.honest r.crew) : a ∈ X.R \ C.bad ∧ B.tops α l = some msg := by obtain ⟨-, _, e, -, z⟩ := tops l hl; cases f.unique e; exact z
    refine one ⟨⟨(tops _ (okΓ.hidden _)).1, X, f.front, f.crew.symm, (tp _ (okΓ.hidden _)).1, by rw [(tp _ (okΓ.hidden _)).2]; nofun⟩, fun κ => ?_⟩
    simp only [rowIn, Target.name, f.front, Option.elim_some, show (B.truth α).1 = _ from (h.fine.settled f fun l hl => (tp l hl).2).1]
  | sub α a j =>
    obtain ⟨-, fx, X, e, x, z⟩ := seed
    obtain ⟨_, r', f⟩ := h.fine.facts ok okΓ fx
    cases f.unique e; cases hr.unique f.at
    exact one ⟨fx, X, e, f.crew.symm, x, z, by simp only [Target.name, e, Option.elim_some]⟩
  | cover α j =>
    have real := seed.2 nofun
    obtain ⟨X, r', f⟩ := h.fine.facts ok okΓ real.1
    cases hr.unique f.at
    refine h.run ok okΓ okL (fun y hy => ?_) id
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact ⟨real, real.1, X, f.front, f.crew.symm, by rw [f.R, f.plan]; exact mem_toList.1 ha⟩
  | mask α a =>
    obtain ⟨-, ⟨fx, X, e, w, w', all, op, tr⟩, -, _, e', -, ha⟩ := seed
    obtain ⟨_, r', f⟩ := h.fine.facts ok okΓ fx
    cases f.unique e; cases f.unique e'; cases hr.unique f.at
    rw [f.crew] at all
    have op' (y) (hy : r.Names α.1 α.2 y) : y ∈ B.opened α := op y (f.plan ▸ hy.2)
    have tr' := tr.trans (h.fine.truth_all okΓ f (fun l hl => (all l hl).1) op').symm
    have safe := h.fine.whole.true okΓ f.at (fun l hl => (all l hl).1) (fun l hl => (all l hl).2) f.round op' tr'
    refine .seq (.map (.ite (fun _ => .map (.of_goes ⟨safe, fun o ho => ?_⟩)) fun no => absurd ⟨r, w, w', f.at, all, op', tr'⟩ no))
    obtain rfl : o = (some (u.2.1.draw u.2.2 α).release, u.2.2) := ((PMF.mem_support_pure_iff _ _).1 ho).trans (Prod.ext (safe.2 α rfl) rfl)
    refine one ⟨⟨fx, X, e, f.crew.symm, ha, by rw [(h.fine.whole.extra.replies _ _ _ (all _ (okΓ.hidden _)).1).1]; nofun⟩, fun κ => ?_⟩
    simp only [rowIn, Target.name, e, Option.elim_some]; rfl

theorem walks_step (h : Good ω Q g key k (B, D) u t) (x : Move C) :
    Walks ε ω Q g key (fun o u' t' => Good ω Q g key k o.2 u' t' ∧ Beside ω k t t') (step ω g Q key.pub (secrets ω key u) k x (B, D)) u t := by
  cases x with
  | call x => exact walks_call ok okΓ okL h x
  | hand n a ν => exact walks_hand ok okΓ okL h n a ν
  | look y => exact walks_look ok okΓ okL h y
  | sees α o =>
    refine h.run ok okΓ okL (fun y hy => ?_) id
    split_ifs at hy with z
    · cases e : front B D α with
      | none => simp [e] at hy
      | some X => rw [e] at hy; cases List.mem_singleton.1 hy; exact ⟨h.fine.fixed' z.2.choose_spec e, z.1⟩
    · cases hy
  | name ν =>
    have key (e : D.key ≠ none) : some (D.key.getD ν) = D.key := by obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.1 e; simp [e]
    exact ⟨h.later ok okΓ { h.fine with handed := fun n a e => ⟨(h.fine.handed n a e).1, (h.fine.handed n a e).2.1, nofun⟩ }
      ⟨{ closed := h.fine.closed }, .refl, key, fun _ _ => rfl⟩ rfl rfl, .refl⟩
  | ask y γ =>
    simp only [step]
    cases hr : B.requests[y.name.1]? with
    | none => exact ⟨h, .refl⟩
    | some r =>
      refine .map ⟨by cases y <;> trivial, fun o ho => ?_⟩
      obtain ⟨m, hit⟩ := moved_peek ho
      have l := h.laid.moved m nofun nofun nofun nofun
      refine ⟨?_, m.beside nofun nofun nofun nofun⟩
      dsimp only; split_ifs with z
      · exact ⟨{ h.fine with }, { l with found := by rintro _ (rfl | e); exacts [⟨r, _, hr, (hit z).choose_spec⟩, l.found _ e] }, h.rowed.moved m⟩
      · exact ⟨h.fine, l, h.rowed.moved m⟩
end HelpersCores.Wire
