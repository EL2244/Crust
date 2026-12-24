import MoulinMajority.Proof.Approvals.JoinPath
import MoulinMajority.Proof.GatePlan
import MoulinMajority.Proof.LinkFindSound
open Common.Hop MoulinMajority.Approvals MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.ByteBlame.Road.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Finding
variable {G : Setup} {α β σ Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {k : Kit G}

def Rests : HubbedM G β → Prop | .ret _ => True | .ask (.inl (.inr (some _))) _ => True | _ => False
theorem Rests.cases {h : HubbedM G β} (u : Rests h) : (∃ y, h = .ret y) ∨ ∃ x f, h = .ask (.inl (.inr (some x))) f := by
  rcases h with y | _ | ⟨(x | _ | x) | x, f⟩ <;> first | exact u.elim | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩
theorem rests_hub (n : ℕ) : Rests (hubM (G := G) n) := trivial
theorem meet_ask (x : Call G) (f : Play.Reply (.inl x) → Prog (Play G) Play.Reply α) (h : HubbedM G (β × List ℕ)) (s) :
    ((∀ z, x = .inr z → ¬ Holds (links (h.via unmark)) z) ∧
      meetM k (.ask (.inl x) f) h s = .ask (.inl x) (fun y => meetM k (f y) h (s.after k x y)) ∧
      meet k (.ask (.inl x) f) (h.via unmark) s = .ask x fun y => meet k (f y) (h.via unmark) (s.after k x y)) ∨
    ∃ y, meetM k (.ask (.inl x) f) h s = meetM k (f y) h s ∧
      meet k (.ask (.inl x) f) (h.via unmark) s = meet k (f y) (h.via unmark) s := by
  rcases x with w | x
  · exact .inl ⟨nofun, rfl, rfl⟩
  by_cases e : Holds (links (h.via unmark)) x
  · cases x <;> first | exact e.elim | exact .inr ⟨none, if_pos e, if_pos e⟩
  · refine .inl ⟨fun _ u => by cases u; exact e, ?_⟩
    cases x <;> first | exact ⟨rfl, rfl⟩ | exact ⟨if_neg e, if_neg e⟩

theorem upTo_erase {f : HubbedM G β → OnBytes.Log G → MetM G α} {f' : CoordinatorProg G β → OnBytes.Log G → Prog (Call G) Reply α}
    (u : ∀ h s, Rests h → (f h s).via unmark = f' (h.via unmark) s) (p : HubbedM G β) :
    ∀ s, (upToM k f p s).via unmark = upTo k f' (p.via unmark) s := by
  induction p with
  | ret a => exact fun s => u _ s trivial
  | draw q g ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x g ih =>
    intro s
    rcases x with (x | _ | x) | _ | _ | _
    · exact congrArg (Prog.ask (.inr x)) (funext fun y => ih y _)
    · exact ih _ s
    · exact u _ s trivial
    · exact ih _ s
    all_goals exact congrArg (Prog.draw (unif Dig)) (funext fun a => ih _ s)
theorem meet_erase (p : Prog (Play G) Play.Reply α) : ∀ (h : HubbedM G (β × List ℕ)) s, Rests h →
    (meetM k p h s).via unmark = meet k p (h.via unmark) s := by
  induction p with
  | ret a => intro h s u; obtain ⟨y, rfl⟩ | ⟨x, f, rfl⟩ := u.cases <;> rfl
  | draw q g ih => exact fun h s u => congrArg (Prog.draw q) (funext fun b => ih b h s u)
  | ask x g ih =>
    intro h s u
    rcases x with x | a
    · obtain ⟨-, e, e'⟩ | ⟨y, e, e'⟩ := meet_ask (k := k) x g h s <;> rw [e, e']
      exacts [congrArg (Prog.ask x) (funext fun y => ih y h _ u), ih y h s u]
    · obtain ⟨y, rfl⟩ | ⟨x, f, rfl⟩ := u.cases
      exacts [ih _ _ s trivial, upTo_erase (f := fun h s => meetM k (g (OnBytes.asked (h.via unmark))) h s)
        (f' := fun h s => meet k (g (OnBytes.asked h)) h s) (fun h s u => ih _ h s u) _ _]
theorem marking_erase (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog (Q ⊕ Mark G) (Two R Mark.Reply) β) :
    ∀ s, (p.serve (marking h) s).via unmark = (p.via unmark).serve h s := by
  induction p with
  | ret a => intro; rfl
  | draw q g ih => exact fun s => congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x g ih =>
    intro s
    rcases x with x | _ | _ | _
    · rw [serve_ask, Hop.via_bind, marking, via_up]
      exact congrArg _ (funext fun r => ih _ _)
    · exact ih _ s
    all_goals exact congrArg (Prog.draw (unif Dig)) (funext fun a => ih _ s)
theorem hub_erase (n : ℕ) : (hubM (G := G) n).via unmark = coordinator n := by
  rw [hubM, Hop.via_map, show (topM n ([], ∅)).via unmark = _ from congrFun (erase_top n) _]; rfl
theorem erased : Erased := fun G k ok g N n A P => by
  refine congrArg _ (funext fun x => (val_unmark k g N P _ _ _).trans ?_)
  congr 1
  rw [caller, Hop.via_map, marking_erase, wire_run, Hop.via_bind, marking_erase, meet_erase _ _ _ (rests_hub n), hub_erase,
    fronted, front, Join.gate_run, map_bind']
  simp only [Hop.via_map, via_up, map_map']; rfl

variable {μ : Mark G → Bool} {n : ℕ}
abbrev Few (μ : Mark G → Bool) (p : Prog (Q ⊕ Mark G) (Two R Mark.Reply) β) (n : ℕ) : Prop :=
  Left (Sum.elim (fun _ => false) μ) (fun _ _ => True) p n
theorem few_upTo {f : HubbedM G β → OnBytes.Log G → MetM G α} (u : ∀ h s n, Rests h → Few μ h n → Few μ (f h s) n) {p : HubbedM G β}
    (h : Few μ p n) (s) : Few μ (upToM k f p s) n := by
  induction p generalizing s n with
  | ret a => exact u _ s n trivial h
  | draw q g ih => exact fun b m => ih b (h b m) s
  | ask x g ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨h.1, fun y => ih y (h.2 y) _⟩, ih _ (h.2 _) s, u _ s n trivial h, ⟨h.1, fun y => ih y (h.2 y) s⟩]
theorem few_meet (p : Prog (Play G) Play.Reply α) : ∀ (h : HubbedM G (β × List ℕ)) s n, Rests h → Few μ h n →
    Few μ (meetM k p h s) n := by
  induction p with
  | ret a => exact fun _ _ _ _ _ => trivial
  | draw q g ih => exact fun h s n u v b _ => ih b h s n u v
  | ask x g ih =>
    intro h s n u v
    rcases x with x | a
    · obtain ⟨-, e, -⟩ | ⟨y, e, -⟩ := meet_ask (k := k) x g h s <;> rw [e]
      exacts [⟨Nat.zero_le _, fun y => ih y h _ n u v⟩, ih y h s n u v]
    · obtain ⟨y, rfl⟩ | ⟨x, f, rfl⟩ := u.cases
      exacts [ih _ _ s n trivial v, few_upTo (f := fun h s => meetM k (g (OnBytes.asked (h.via unmark))) h s)
        (fun h s n u v => ih _ h s n u v) (v.2 _) _]
theorem few_marking (h : (x : Q) → σ → Prog Q' R' (R x × σ)) {p : Prog (Q ⊕ Mark G) (Two R Mark.Reply) β} (u : Few μ p n) (s) :
    Few μ (p.serve (marking h) s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q f ih => exact fun b m => ih b (u b m) s
  | ask x f ih =>
    rcases x with x | x
    · exact Left.bind ((left_up (fun _ => rfl) (any_true (h x s)) n).mono fun _ _ v => v.2 ▸ ih _ (u.2 _) _)
    · exact ⟨u.1, fun y => ih y (u.2 y) s⟩
theorem few_map (f : α → β) {p : Prog (Q ⊕ Mark G) (Two R Mark.Reply) α} (u : Few μ p n) : Few μ (f <$> p) n :=
  Left.bind (f := fun a => .ret (f a)) u
theorem counted : Counted := fun G k _ n A pk => by
  have all (μ : Mark G → Bool) (dr : μ .dr = false) (one : ∀ l h, (μ .begin).toNat + (μ (.nu l h)).toNat ≤ 1) :
      Law.Calls (Sum.elim (fun _ => false) μ) (caller k n A pk) n := by
    have : Finding.Spent μ (topM n) n fun _ _ => True :=
      spent_up' fun a => spent_bind fun s => (spent_life dr one a _ n _ n le_rfl s).mono fun _ _ _ => spent_pure trivial
    refine Left.calls (few_map _ (few_marking _ (Left.bind ((few_marking _ (few_meet _ _ _ _ (rests_hub n) (few_map _ (this _))) _).mono
      fun r m _ => few_map _ ((left_up (fun _ => rfl) (any_true _) m).mono fun _ _ _ => trivial))) _))
  have e1 : isBegin (G := G) = Sum.elim (fun _ => false) fun x => isBegin (.inr x) := by funext x; rcases x with x | x <;> rfl
  have e2 : isNu (G := G) = Sum.elim (fun _ => false) fun x => isNu (.inr x) := by funext x; rcases x with x | x <;> rfl
  rw [e1, e2]; exact ⟨all _ rfl fun _ _ => le_rfl, all _ rfl fun _ _ => le_rfl⟩
end MoulinMajority.ByteBlame.Road.Gate
